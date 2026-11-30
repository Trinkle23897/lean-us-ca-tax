import TaxLaw.MixtureCreditReading

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure DyedFuelRemoval where
  date : Date
  dieselOrKerosene : Bool
  removedFromApprovedTerminalByClaimant : Bool
  indeliblyDyedExempt4082a : Bool
  samePersonPaidAndReported4081 : Bool
  /-- Tax paid once on the eligible quantity including the tank fee.
      Exclude all gallons whose tax was credited or refunded. -/
  unrecovered4081Cents : Nat
  separateClaimReportTimely6511 : Bool
  treasurySatisfied : Bool
  deriving Repr, ToJson, FromJson

-- P.L. 119-21 §70525(c) first applies 180 days after enactment.
def firstDyedDay := California.Statute.plusDays 180 ⟨2025,7,4⟩
def dyedEligible (q : DyedFuelRemoval) :=
  q.date.valid2025 && q.date.stamp ≥ firstDyedDay.stamp && q.dieselOrKerosene &&
    q.removedFromApprovedTerminalByClaimant && q.indeliblyDyedExempt4082a &&
    q.samePersonPaidAndReported4081 && q.unrecovered4081Cents > 0

def payment6435 (q : DyedFuelRemoval) :=
  if dyedEligible q && q.separateClaimReportTimely6511 && q.treasurySatisfied
  then q.unrecovered4081Cents else 0

def eligibleKerosene (day : Nat) : DyedFuelRemoval :=
  ⟨⟨2025,12,day⟩,true,true,true,true,122000,true,true⟩

theorem last_day_removal :
    firstDyedDay.stamp = 20251231 ∧ payment6435 (eligibleKerosene 30) = 0 ∧
    payment6435 (eligibleKerosene 31) = 122000 ∧
    payment6435 {eligibleKerosene 31 with samePersonPaidAndReported4081 := false} = 0 := by decide +kernel

inductive TankException where
  | ordinary | under4082f2 | last4041d5 | under4082e2 | dyed6435 (q : DyedFuelRemoval)
  deriving Repr, ToJson, FromJson

def tankCategory : TankException → Nat
  | .ordinary => 0
  | .under4082f2 => 1
  | .last4041d5 => 2
  | .under4082e2 => 3
  | .dyed6435 q => if dyedEligible q then 4 else 0

def tankRows (x : TankException) : CreditRows :=
  let k := tankCategory x
  [[money (k == 0) 0, note true "Test the LUST portion separately before claiming a refund, credit or payment"],
   [note (k == 1) "§4081(a) exemption under §4082(f)(2)"],
   [note (k == 2) "Last sentence of §4041(d)(5) exemption"],
   [note (k == 3) "Zero §4081(a)(2)(B) increment under §4082(e)(2)"],
   [note (k == 4) "Include the tank component once in eligible indelibly dyed fuel recovery"]]

def dyedRows (x : DyedFuelRemoval) : CreditRows :=
  [[clause x.date.valid2025 False (.cents (payment6435 x)),
    requireReview (!x.date.valid2025 || (dyedEligible x && !(x.separateClaimReportTimely6511 && x.treasurySatisfied)))
      "Confirm date and Treasury substantiation on Schedule 5 of Form 8849 with §48.6435-1T taxpayer report"],
   [note x.removedFromApprovedTerminalByClaimant "Claimant removes fuel from an approved terminal",
    clause True False (.date firstDyedDay)],
   [note (dyedEligible x) "Eligible indelibly dyed diesel or kerosene"],
   [clause x.samePersonPaidAndReported4081 False (.cents x.unrecovered4081Cents)],
   [note x.indeliblyDyedExempt4082a "§4082(a) exemption required"],
   [note true "§6675 excess claim penalty"]]

inductive FuelPaymentBasis where
  | vendor6416a4 | farming6420 | gasoline6421 | other6427 | dye6435 (removed : Date) | outside
  deriving Repr, ToJson, FromJson

def coveredFuelClaim : FuelPaymentBasis → Bool
  | .dye6435 d => d.valid2025 && d.stamp ≥ firstDyedDay.stamp
  | .outside => false
  | _ => true

structure FuelErratum where
  basis : FuelPaymentBasis
  claimedCents : Nat
  paidCents : Nat
  allowableCents : Nat
  reasonableCause : Bool
  lastLegalFilingDay : Date
  assessmentDay : Date
  ordinaryAssessmentPeriodChecked : Bool
  deriving Repr, ToJson, FromJson

def fuelExcess (x : FuelErratum) := x.claimedCents-x.allowableCents
def fuelPenalty (x : FuelErratum) :=
  if coveredFuelClaim x.basis && fuelExcess x > 0 && !x.reasonableCause
  then max 1000 (2*fuelExcess x) else 0
def assessmentCutoff (x : FuelErratum) := ISO.afterMonths x.lastLegalFilingDay 36
def fuelAssessment (x : FuelErratum) : Option Nat := do
  let limit := assessmentCutoff x
  guard (x.ordinaryAssessmentPeriodChecked && x.lastLegalFilingDay.valid && x.assessmentDay.valid &&
    limit.valid && x.paidCents ≤ x.claimedCents)
  if !coveredFuelClaim x.basis || x.assessmentDay.stamp > limit.stamp then return 0
  return x.paidCents-x.allowableCents+fuelPenalty x

def penaltyRows (x : FuelErratum) : CreditRows :=
  let k := coveredFuelClaim x.basis
  let penalized := k && fuelExcess x > 0 && !x.reasonableCause
  [[clause k False (.cents (fuelPenalty x)), note penalized "Additional to applicable criminal penalties"],
   [clause penalized False (.cents (2*fuelExcess x))],
   [money penalized 10],
   [clause k False (.cents (fuelExcess x))],
   [clause k False (.cents x.claimedCents)],
   [clause k False (.cents x.allowableCents)],
   [note k "Assess and collect under §6206"]]

def assessmentRow (x : FuelErratum) : CreditRows :=
  let payable := fuelAssessment x
  let as4041 := match x.basis with | .other6427 => true | _ => false
  [[clause payable.isSome False (.cents (payable.getD 0)),
    clause (coveredFuelClaim x.basis && payable.isSome) False (.date (assessmentCutoff x)),
    requireReview payable.isNone "Check last filing date, assessment periods and actual amount refunded",
    note (coveredFuelClaim x.basis) "Claimant liable on the paid excess and §6675 penalty as §4081 tax",
    note as4041 "For §6427 use §4041 or §4081 as applicable"]]

def petroleumError (claimed paid : Nat) : FuelErratum :=
  ⟨.gasoline6421,claimed,paid,1500,false,⟨2026,1,31⟩,⟨2029,1,31⟩,true⟩

theorem excessive_claim_and_excessive_payment :
    let x := petroleumError 2400 1700
    fuelAssessment x = some 2000 ∧ fuelAssessment {x with reasonableCause := true} = some 200 ∧
    fuelAssessment {x with assessmentDay := ⟨2029,2,1⟩} = some 0 ∧
    fuelPenalty (petroleumError 1500 1500) = 0 ∧ fuelPenalty (petroleumError 1501 0) = 1000 := by decide +kernel

inductive FuelExciseIssue where
  | mixtureQuarter (x : FuelQuarter)
  | tankComponent (x : TankException)
  | dyedAndRetaxed (x : DyedFuelRemoval)
  | fuelExcessAssessment (x : FuelErratum)
  | fuelExcessPenalty (x : FuelErratum)
  deriving Repr, ToJson, FromJson

def exciseFuelsPlan : FuelExciseIssue → Plan CreditEffect
  | .mixtureQuarter x => ⟨"US:6426",endedMixRules x ++ activeMixRules x⟩
  | .tankComponent x => ⟨"US:6430",tankRows x⟩
  | .dyedAndRetaxed x => ⟨"US:6435",dyedRows x⟩
  | .fuelExcessAssessment x => ⟨"US:6206",assessmentRow x⟩
  | .fuelExcessPenalty x => ⟨"US:6675",penaltyRows x⟩

abbrev mixedFuelsRule := readPlan exciseFuelsPlan
theorem mixedFuels_cases (k : String) (x : FuelExciseIssue) (v : Judgments CreditEffect) :
    resolve (mixedFuelsRule k) x = some v ↔ permits (mixedFuelsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
