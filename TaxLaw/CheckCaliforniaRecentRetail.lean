import TaxLaw.CheckCaliforniaDeficiencyService

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)
open Procedure (months quarterEnd monthEndAfter)

def afterQuarter (d : Date) (years : Nat) := months (monthEndAfter (quarterEnd d) 1) (12*years)

inductive VoluntaryFiler where
  | outOfStateRetailer (engaged6203 voluntarilyRegistered : Bool)
  | inStatePurchaser (individualVoluntaryReturn outsideSellerForCaliforniaUse : Bool)
      (retailer6015 priorIndividualReturn priorIncomeTaxReturnAmount vehicleVesselAircraft : Bool)
  | other
  deriving Repr, ToJson, FromJson

structure Voluntary where
  filer : VoluntaryFiler
  quarter : Date
  previouslyRegistered : Bool
  previouslyContactedOnSection : Bool
  departmentFoundReasonableCause : Bool
  negligenceOrIntentionalDisregardOrEvasion : Bool
  fraud : Bool
  deriving Repr, ToJson, FromJson

def firstAccount (buyer : Bool) (x : Voluntary) :=
  match x.filer with
  | .outOfStateRetailer engaged registered => !buyer && engaged && registered && !x.fraud
  | .inStatePurchaser filed out retail old prior specific => buyer && filed && out && !retail && !old && !prior && !specific
  | .other => false

def volunteerRun (buyer : Bool) (x : Voluntary) :=
  recordWhen (firstAccount buyer x && !x.previouslyRegistered && !x.previouslyContactedOnSection &&
    x.departmentFoundReasonableCause && !x.negligenceOrIntentionalDisregardOrEvasion)
    x.quarter.valid "Supply a date within the assessed quarter." (afterQuarter x.quarter 3)

def volunteerLaw (buyer : Bool) (x : Voluntary) :=
  recordLaw (¬x.negligenceOrIntentionalDisregardOrEvasion ∧ x.departmentFoundReasonableCause ∧
    ¬x.previouslyContactedOnSection ∧ ¬x.previouslyRegistered ∧
    ((buyer ∧ x.filer = .inStatePurchaser true true false false false false) ∨
      (¬buyer ∧ ¬x.fraud ∧ x.filer = .outOfStateRetailer true true)))
    x.quarter.valid "Supply a date within the assessed quarter."
    (fun d => d = months (monthEndAfter (quarterEnd x.quarter) 1) 36)

theorem volunteer_agrees (b : Bool) (x : Voluntary) (y : Outcome Date) :
    volunteerRun b x = y ↔ volunteerLaw b x y := by
  apply record_agrees
  · cases h : x.filer <;> simp [firstAccount,h] <;> grind
  · rfl
  · intro d; exact eq_comm

def voluntaryRegistration (b : Bool) : Rule :=
  rule (volunteerLaw b) (volunteerRun b) (volunteer_agrees b)
    ⟨if b then .inStatePurchaser true true false false false false else .outOfStateRetailer true true,
      ⟨2025,4,1⟩,false,false,true,false,false⟩

structure Withdrawal where
  unnotifiedRecordedGeneralPartnerNaturalPerson : Bool
  ownershipChange6005OnWithdrawal : Bool
  change : Date
  fraudOrEvasion : Bool
  interestInCorporateSuccessor : Bool
  determinationSection : Nat
  assessedPeriodStarts : Date
  selfAssessmentDue : Date
  deriving Repr, ToJson, FromJson


def withdrawalDates (x : Withdrawal) :=
  x.change.valid && x.assessedPeriodStarts.valid && x.selfAssessmentDue.valid

def withdrawalRun (x : Withdrawal) : Outcome (Option Date × Bool) :=
  recordWhen (x.unnotifiedRecordedGeneralPartnerNaturalPerson && x.ownershipChange6005OnWithdrawal &&
    !x.fraudOrEvasion && !x.interestInCorporateSuccessor)
    (withdrawalDates x) "Supply valid dates."
    ((if [6486,6515,6536].contains x.determinationSection && x.change.stamp < x.assessedPeriodStarts.stamp then
       some (afterQuarter x.change 4) else none,decide (x.selfAssessmentDue.stamp ≥ (afterQuarter x.change 3).stamp)))

def withdrawalLaw (x : Withdrawal) : Outcome (Option Date × Bool) → Prop :=
  recordLaw (¬x.interestInCorporateSuccessor ∧ ¬x.fraudOrEvasion ∧
    x.ownershipChange6005OnWithdrawal ∧ x.unnotifiedRecordedGeneralPartnerNaturalPerson)
    (withdrawalDates x) "Supply valid dates."
    fun v => (∀ d, v.1 = some d ↔ d = afterQuarter x.change 4 ∧ x.assessedPeriodStarts.stamp > x.change.stamp ∧
      x.determinationSection ∈ [6486,6515,6536]) ∧
      (v.2 ↔ ¬x.selfAssessmentDue.stamp < (afterQuarter x.change 3).stamp)

theorem withdrawal_agrees (x : Withdrawal) (y : Outcome (Option Date × Bool)) :
    withdrawalRun x = y ↔ withdrawalLaw x y := by
  apply record_agrees
  · simp; grind
  · rfl
  · rintro ⟨a,b⟩; rw [Prod.mk.injEq,option_iff_some _ a,bool_equivalence _ b]; simp; grind

def withdrawal : Rule := rule withdrawalLaw withdrawalRun withdrawal_agrees ⟨true,true,⟨2022,1,10⟩,false,false,6515,⟨2024,7,1⟩,⟨2025,4,30⟩⟩


inductive Knowledge where
  | complianceAudit (day : Date)
  | writtenByEntityOrRepresentative (day : Date)
  | filingElsewhere | none
  deriving Repr, ToJson, FromJson

structure Termination where
  dissolvedTerminatedOrAbandoned : Date
  knowledge : Knowledge
  deriving Repr, ToJson, FromJson

def firstKnowledge (x : Termination) := match x.knowledge with
  | .complianceAudit d | .writtenByEntityOrRepresentative d => some d
  | _ => none

def lastNotice (x : Termination) :=
  let endAt := (afterQuarter x.dissolvedTerminatedOrAbandoned 8).stamp
  min endAt (((firstKnowledge x).map (fun d => (afterQuarter d 3).stamp)).getD endAt)

def officerDates (x : Termination) :=
  x.dissolvedTerminatedOrAbandoned.valid && (firstKnowledge x).all (·.valid)

def officerRun (x : Termination) : Outcome Nat :=
  recordWhen (true)
    (officerDates x) "Supply valid dates."
    (lastNotice x)

def officerLaw (x : Termination) : Outcome Nat → Prop :=
  recordLaw (True)
    (officerDates x) "Supply valid dates."
    fun v => v ≤ (afterQuarter x.dissolvedTerminatedOrAbandoned 8).stamp ∧
      (∀ d, firstKnowledge x = some d → v ≤ (afterQuarter d 3).stamp) ∧
      (v = (afterQuarter x.dissolvedTerminatedOrAbandoned 8).stamp ∨
        ∃ d, firstKnowledge x = some d ∧ v = (afterQuarter d 3).stamp)

theorem officer_agrees (x : Termination) (y : Outcome Nat) :
    officerRun x = y ↔ officerLaw x y := by
  apply record_agrees
  · simp
  · rfl
  · intro v; unfold lastNotice; cases firstKnowledge x <;> simp <;> omega

def officer : Rule := rule officerLaw officerRun officer_agrees ⟨⟨2024,9,30⟩,.writtenByEntityOrRepresentative ⟨2025,7,1⟩⟩


structure Collateral where
  account : Account
  subjectToPart : Bool
  useFuelUserOrVendor : Bool
  agencyFindsNecessary : Bool
  averageLiabilityCents : Nat
  monthlyRatherThanQuarterly : Bool
  showCause6070OrPermitRevokedOrSuspended : Bool
  completeTimelyYears : Nat
  deriving Repr, ToJson, FromJson

def securityFactor (x : Collateral) :=
  if x.account == .sales && x.showCause6070OrPermitRevokedOrSuspended then
    if x.monthlyRatherThanQuarterly then 5 else 3
  else if x.monthlyRatherThanQuarterly then 3 else 2

def securityRun (p : Account) (x : Collateral) : Outcome (Bool × Option Nat × Bool) :=
  let top := if p == .sales then 5000000 else 1000000
  let limit := if p == .useFuel then none else some (min top (securityFactor x*x.averageLiabilityCents))
  ordinaryWhen (p == x.account && x.subjectToPart && (p != .useFuel || x.useFuelUserOrVendor))
    (x.agencyFindsNecessary,limit,p == .sales && x.completeTimelyYears ≥ 3)

def securityLaw (p : Account) (x : Collateral) :=
  let top := if p == .sales then 5000000 else 1000000
  let risk := x.averageLiabilityCents*securityFactor x
  effectLaw ((p = .useFuel → x.useFuelUserOrVendor) ∧ x.subjectToPart ∧ x.account = p)
    fun (v : Bool × Option Nat × Bool) => v.1 = x.agencyFindsNecessary ∧
      (∀ n, v.2.1 = some n ↔ p ≠ .useFuel ∧ n ≤ risk ∧ n ≤ top ∧ (n = risk ∨ n = top)) ∧
      (v.2.2 ↔ 2 < x.completeTimelyYears ∧ p = .sales)

theorem security_agrees (p : Account) (x : Collateral) (y : Outcome (Bool × Option Nat × Bool)) :
    securityRun p x = y ↔ securityLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,n,d⟩
    rw [Prod.mk.injEq,Prod.mk.injEq,bool_equivalence _ d,option_iff_some _ n]
    simp [Nat.mul_comm]; grind

def collateral (p : Account) : Rule :=
  rule (securityLaw p) (securityRun p) (security_agrees p) ⟨p,true,true,true,2000000,true,true,3⟩

end TaxLaw.CheckCalifornia.Recent
