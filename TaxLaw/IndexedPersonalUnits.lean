import TaxLaw.IndexedExemptions
import TaxLaw.JointCustodyTest
import TaxLaw.DeductionChoices
import TaxLaw.SeparateDenominators
import TaxLaw.IndividualEstimateLaw

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open TaxCode.Individual (Filing)
open PersonalCredit (Id6109)
open Definitions (Vision)

-- FTB Tax News October 2025, June-to-June California CPI.
-- Each phaseout threshold has its own rounded prior-year amount.
def indexed25 (prior : Nat) := Definitions.indexCA prior 300
def priorThreshold : Filing → Nat
  | .mfj | .qss => 489719
  | .hoh => 367291
  | _ => 244857

def cpiDelivery := quarterDate true ⟨2025,8,1⟩
def indexFactor25 : EstimateLine := [clause True False (.rate 103 100)]

theorem annual_cpi_alignment (s : Filing) :
    (indexed25 (priorThreshold s) : Int) = California.threshold s ∧
    indexed25 149 = 153 ∧ indexed25 461 = 475 ∧ indexed25 592 = 610 ∧
    indexed25 95779 = 98652 ∧ indexed25 5540 = 5706 := by
  cases s <;> decide +kernel

structure ExemptPerson where
  ageAtClose : Nat
  claimedForThatCalendarYear : Bool
  -- 'none' means no blindness claim. Values describe the better corrected eye.
  sight : Option Vision
  deriving Repr,ToJson,FromJson

structure HouseholdExemptions where
  status : Filing
  federalAGI : Int
  first : ExemptPerson
  spouse : Option ExemptPerson
  separateSpouseNoGrossIncome : Bool
  splitResidentJoint : Bool
  qualifyingDependents : List Id6109
  normal540NRshare : Option (Nat × Nat) := none
  deriving Repr,ToJson,FromJson

def canTake (p : ExemptPerson) := !p.claimedForThatCalendarYear
def visionUnit (p : ExemptPerson) := canTake p && p.sight.any Definitions.blind
def olderUnit (p : ExemptPerson) := canTake p && p.ageAtClose ≥ 65
def jointStatus (s : Filing) := s == .mfj || s == .qss
def residentUnits (x : HouseholdExemptions) :=
  let other := if x.status == .mfj then x.spouse.toList else []
  let family := x.first :: other
  let personal := (family.filter canTake).length + (if x.status == .qss && canTake x.first then 1 else 0)
  let spouseVision := x.status == .mfs && x.separateSpouseNoGrossIncome && x.spouse.any visionUnit
  (personal, (family.filter olderUnit).length, (family.filter visionUnit).length,spouseVision)
def unitsValid (x : HouseholdExemptions) :=
  (x.status != .mfj || x.spouse.isSome) &&
  (x.spouse.isNone || x.status == .mfj || x.status == .mfs) &&
  (!x.splitResidentJoint || x.status == .mfj && x.normal540NRshare.isSome) &&
  (x.first::x.spouse.toList).all (fun person => person.sight.all (fun v => v.denominator > 0)) &&
  (!x.first.claimedForThatCalendarYear || x.qualifyingDependents.isEmpty)
def exemptUnits (x : HouseholdExemptions) : ParentLaw.Exemptions :=
  let (base,old,blind,apart) := residentUnits x
  ⟨x.status,x.federalAGI,base+old+blind+(if apart then 1 else 0),x.qualifyingDependents⟩
def exemptionsDue (x : HouseholdExemptions) : Option Nat :=
  if !unitsValid x then none else
    let n := (ParentLaw.exemption (exemptUnits x)).toNat
    match x.normal540NRshare with
    | none => some n
    | some (here,world) => (ExchangeGainLaw.limitClaim ⟨.normal,n,here,world⟩).join

def unitAnswer (x : HouseholdExemptions) : EstimateLine :=
  let z := exemptionsDue x
  baseLine z.isSome (z.getD 0) ++ missingEstimate z.isNone
    "Check claimed status, vision, spouse, both taxable amounts and any nonresident share."

-- §17054(d) identification is distinct from eligibility as a dependent.
def properId (year : Nat) (id : Id6109) :=
  if year < 2015 then true else
  if year < 2018 then (match id with | .correct => true | _ => false)
  else PersonalCredit.usable id
def reducedDependentYears (year : Nat) (directorNotified : Bool) :=
  year ≥ 2009 && year < (if directorNotified then 2013 else 2011)

def exemptionHistoryRows (q : Nat × Bool × Id6109) : List EstimateLine :=
  let year := q.1
  let id := q.2.2
  let substituted := match id with | .ineligibleAlternative b => b | _ => false
  let usable := properId year id
  let ordinary := match id with | .correct => true | _ => false
  [taxLine (year ≥ 2015 && year < 2018 && !usable) "Require the listed §6109 identifier.",
   taxLine (year ≥ 2018 && !usable) "Deny the dependent credit for lack of identification.",
   taxLine (year ≥ 2018 && ordinary) "Correct §6109 number.",
   taxLine (year ≥ 2018 && substituted) "Ineligible for a number. FTB substitute accepted.",
   taxLine (!usable) "FTB may use math-error assessment. Apply the latest §19306, §19307, §19308 or §19311 refund deadline.",
   taxLine (reducedDependentYears year q.2.1) "Use the individual exemption for each dependent.",
   taxLine (year ≥ (if q.2.1 then 2013 else 2011)) "Restore the independently indexed dependent amount."]

structure ExemptionEdition where
  annual2025 : HouseholdExemptions
  identificationQuestion : Nat × Bool × Id6109
  deriving Repr,ToJson,FromJson

def exemptionRows (f : ExemptionEdition) : List EstimateLine :=
  let x := f.annual2025
  let (base,old,vision,separate) := residentUnits x
  let group := exemptUnits x
  let ready := unitsValid x
  let dollars := (153-ParentLaw.phase group).toNat
  let personal := base*dollars
  let couple := jointStatus x.status
  [unitAnswer x,
   baseLine (ready && !couple) personal,
   baseLine (ready && couple) personal ++
    [clause (x.splitResidentJoint && ready) False (.fractionalDollars personal 2)],
   baseLine ready (old*dollars),
   baseLine ready (ParentLaw.permittedUnits group * (475-ParentLaw.phase group).toNat) ++
     taxLine (f.identificationQuestion.1 == 1999) "No dependent inflation adjustment for 1999."] ++
     exemptionHistoryRows f.identificationQuestion ++
  [baseLine ready (vision*dollars),baseLine (ready && separate) dollars,
   taxLine (ready && (x.first.sight.any Definitions.blind || x.spouse.any (fun p => p.sight.any Definitions.blind)))
    "Meets the corrected acuity or 20-degree visual field test.",
   baseLine (ready && (!canTake x.first || x.spouse.any (fun p => !canTake p))) 0,
   taxLine true "Index each applicable unit annually.",cpiDelivery,indexFactor25,
   baseLine true (indexed25 149) ++ baseLine true (indexed25 461),baseLine true (2*indexed25 149)]

def creditStepsRows (x : HouseholdExemptions) : List EstimateLine :=
  let f := x.status
  let e := exemptUnits x
  let cut := (ParentLaw.phase e).toNat
  let threshold := indexed25 (priorThreshold f)
  [baseLine true cut,baseLine (jointStatus f) (2*cut),baseLine (f == .mfs) 1250,
   baseLine true (153-cut) ++ baseLine true (475-cut),
   baseLine true threshold,baseLine (jointStatus f) threshold,baseLine (f == .hoh) threshold,
   baseLine (f == .single) threshold,baseLine (f == .mfs) threshold,
   taxLine true "Apply reductions by unit.",unitAnswer x,
   taxLine true "Also reduce any applicable §17054.6 credit.",
   baseLine (unitsValid x && x.normal540NRshare.isSome) (ParentLaw.exemption e).toNat,
   taxLine true "Use §17021.5 to determine marital status.",
   baseLine true (indexed25 (priorThreshold f)),taxLine true "Tax year is after 1990."]

def splitThreshold (extra : Nat) : HouseholdExemptions :=
  ⟨.mfj,504411+extra,⟨65,false,some ⟨20,200,201⟩⟩,some ⟨63,false,none⟩,false,true,
    [.correct,.ineligibleAlternative true,.missing],some (250000,500000)⟩

theorem two_states_phase_first :
    exemptionsDue (splitThreshold 0) = some 781 ∧
    exemptionsDue (splitThreshold 1) = some 763 ∧
    exemptionsDue (splitThreshold 2500) = some 763 ∧
    exemptionsDue (splitThreshold 2501) = some 745 ∧
    properId 2017 (.ineligibleAlternative true) = false ∧
    properId 2018 (.ineligibleAlternative true) = true := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
