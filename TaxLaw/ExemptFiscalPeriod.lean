import TaxLaw.ExemptionComponents
import TaxLaw.EntityTimeliness

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ParcelClaims
open California (Date)

inductive ExemptEntityKind where
  | college | cemetery | church | religious | exhibition | veteransOrganization
  | tribal | welfare | publicSchool | freeLibrary | freeMuseum
  | communityCollege | stateCollege | stateUniversity | other
  deriving Repr, DecidableEq, ToJson, FromJson

-- Chapter 72, Statutes of 2025 adds public schools to §§271 and 271.5.
-- §270 already includes them and has a larger class of institutions.
def acquisitionClass (old : Bool) (d : Date) : ExemptEntityKind → Bool
  | .freeLibrary | .freeMuseum | .communityCollege | .stateCollege | .stateUniversity | .other => false
  | .publicSchool => !old && d.year≥2026
  | _ => true

structure ExemptRollPeriod where
  fiscalStartYear : Nat
  kind : ExemptEntityKind
  claim : EntityClaim
  exemptionOtherwiseAvailable : Bool
  existedOnLien : Bool
  wouldHaveQualifiedOnLien : Bool
  approval2545ApartFromDates : Bool
  specialReliefInsteadOf270 : Bool
  authorizedLastDay : Option Date
  -- On the §214.01 route, §271(d) still limits any midyear recovery.
  irrevocableQualifiedDays : Nat
  deriving Repr, ToJson, FromJson

namespace ExemptRollPeriod
def approvalRequired (q : ExemptRollPeriod) := q.kind== .welfare || q.kind== .veteransOrganization
def validClaim (q : ExemptRollPeriod) :=
  q.claim.filed.valid && q.exemptionOtherwiseAvailable &&
    q.claim.reliefUnderSelectedSectionAndCountingConventionsConfirmed
def cutoff (q : ExemptRollPeriod) (nominal : Date) := q.authorizedLastDay.getD nominal
def annual (q : ExemptRollPeriod) : Option RollCorrection :=
  let due := q.cutoff ⟨q.fiscalStartYear+1,1,1⟩
  let lateAnnual := match q.claim.occasion with | .annual false => true | _ => false
  let earlier := q.claim.filed.stamp ≤ due.stamp
  if lateAnnual && q.validClaim && q.kind != .other && due.valid && q.claim.filed.year≥q.fiscalStartYear &&
      (!q.approvalRequired || q.approval2545ApartFromDates) &&
      (earlier || !q.specialReliefInsteadOf270)
  then some (remedy q.claim (some due) 365 (if earlier then 10 else 15)) else none
def fiscalStart (q : ExemptRollPeriod) : Date := ⟨q.fiscalStartYear,7,1⟩
def fiscalEnd (q : ExemptRollPeriod) : Date := ⟨q.fiscalStartYear+1,7,1⟩
-- Input counts qualified days in the fiscal year, which may exclude
-- interruptions. Check the maximum against the actual acquisition date.
def period (q : ExemptRollPeriod) (old : Bool) : Option (Nat × Date × Nat) :=
  let c := q.claim
  match c.occasion with
  | .annual _ => none
  | .irrevocable day =>
    if day.valid && q.validClaim && q.kind== .welfare &&
        0 < q.irrevocableQualifiedDays && q.irrevocableQualifiedDays ≤ 365
    then some (0,q.cutoff day,q.irrevocableQualifiedDays) else none
  | .acquisition day days =>
    let before := day.stamp < q.fiscalStart.stamp
    let count := if before then 365 else days
    let validDays := before || (days>0 && days≤365 && days≤Home.ordinal q.fiscalEnd-Home.ordinal day)
    if q.validClaim && day.valid && (⟨q.fiscalStartYear,1,1⟩ : Date).stamp < day.stamp &&
      day.stamp < q.fiscalEnd.stamp && day.stamp ≤ c.filed.stamp &&
      acquisitionClass old day q.kind && q.wouldHaveQualifiedOnLien && validDays
    then some (if before then (if q.existedOnLien then 1 else 2) else 3,
               q.cutoff (entityDeadline day),count)
    else none
def acquisition (q : ExemptRollPeriod) (old : Bool) : Option RollCorrection := do
  let (reason,due,days) ← q.period old
  let late := q.claim.filed.stamp>due.stamp
  if !due.valid || (reason==0 && !late) then none
  else some (remedy q.claim (some due) days (if late then 15 else 0))

-- 36,500 units per cent, retaining exact proration and percentage.
def refundOrCancel (a : Option RollCorrection) :=
  fractionLine a.isSome ((a.map (fun r => r.refundUnits + r.cancelUnits)).getD 0) 3650000
def retainedPortion (a : Option RollCorrection) :=
  fractionLine a.isSome ((a.map (·.retainedOnEligibleUnits)).getD 0) 3650000
def atPercent (a : Option RollCorrection) (p : Nat) := a.filter (fun d => d.beforeCapPercent==p)
def annualRows (q : ExemptRollPeriod) : List EstimateLine :=
  let a := q.annual
  [metTest a.isSome,refundOrCancel (atPercent a 90),refundOrCancel (atPercent a 85),
   retainedPortion a,taxLine q.approvalRequired "§254.5 applies except for the specified dates."]
def rows (q : ExemptRollPeriod) (old : Bool) : List EstimateLine :=
  let a := q.acquisition old
  let data := q.period old
  let (n,due,count) := data.getD (0,q.fiscalStart,0)
  let full := atPercent a 100
  let late := atPercent a 85
  let onTime (k : Nat) := refundOrCancel (full.filter (fun _ => k==n))
  [quarterDate (data.isSome && n>0) due,onTime 1,onTime 2,onTime 3,
   refundOrCancel late,retainedPortion late,rateAtRow (late.isSome && (n==3 || (n==0 && count<365))) count 365]
def correctionRows (q : ExemptRollPeriod) : List EstimateLine :=
  let a := q.annual.orElse (fun () => q.acquisition false)
  let later := a.any (·.mustCorrectRoll)
  [taxLine (a.isSome && !later) "Enroll the allowed exemption.",
   taxLine later "Assessor initiates roll correction. Auditor adjusts on notice.",
   refundOrCancel a ++ taxLine a.isSome (if q.claim.paid then "Refund under §5096." else "Cancel under §4985.") ++
     taxLine (a.any (fun r => r.beforeCapPercent < 100)) "Installments available for unpaid balance under §4186 et seq."]
end ExemptRollPeriod

def transferredEntityRows (q : ExemptEntityKind × Date × Bool) (old : Bool) : List EstimateLine :=
  let (kind,transferDate,previousGrantAndTransferred) := q
  let endOld := previousGrantAndTransferred && transferDate.valid && acquisitionClass old transferDate kind
  [quarterDate endOld transferDate ++ taxLine endOld "End old award. Test new claim under §271.",
   taxLine endOld "Assess escape under §531.1."]
def clinicDeadline (late : Bool) : ExemptRollPeriod :=
  ⟨2025,.welfare,freeClinic late,true,true,true,true,false,none,365⟩
def delayedAnnualReturn : ExemptRollPeriod :=
  {clinicDeadline true with claim := {freeClinic true with occasion := .annual false}}
def dedicationLate : ExemptRollPeriod :=
  { clinicDeadline true with
    claim := { freeClinic true with occasion := .irrevocable ⟨2025,12,22⟩ },
    irrevocableQualifiedDays := 100 }
def newExemptSchool (y : Nat) : ExemptRollPeriod :=
  ⟨y,.publicSchool,⟨.acquisition ⟨y,4,1⟩ 365,⟨y,6,1⟩,100000,true,true,true⟩,
    true,false,true,true,false,none,365⟩
def schoolSale (y : Nat) : ExemptEntityKind × Date × Bool := (.publicSchool,⟨y,4,1⟩,true)
theorem irrevocable_late_partial :
    ((dedicationLate.acquisition true).map (·.cancelUnits))=some (850*3650000) ∧
    (({ dedicationLate with kind := .other } : ExemptRollPeriod).acquisition true).isNone=true := by decide
set_option maxRecDepth 12000 in
theorem school_acquisitions_added :
    ((newExemptSchool 2025).acquisition true).isSome=false ∧
    ((newExemptSchool 2025).acquisition false).isSome=false ∧
    ((newExemptSchool 2026).acquisition false).isSome=true := by decide
set_option maxRecDepth 12000 in
theorem clinic_late_cap_on_prorated_relief :
    (((clinicDeadline false).acquisition true).map (·.cancelUnits))=some (2820*3650000) ∧
    (((clinicDeadline true).acquisition true).map (·.cancelUnits))=some (2570*3650000) := by decide

end TaxLaw.IncomeDeductionsLaw
