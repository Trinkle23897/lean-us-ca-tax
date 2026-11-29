import TaxLaw.PropertyAssistance

namespace TaxLaw.Postponement
open SourceReading Lean
open California (Date)

inductive Recipient where
  | claimant | survivingSpouse | chosenQualified | chosenHousehold | decisionByFTB | none | review
  deriving DecidableEq

structure HouseholdEntitlement where
  grossClaim : Nat
  ownerClaim : Bool
  multipleQualifiedOwnersNotAgreed : Bool
  claimantSelectedForHousehold : Bool
  anotherSpouseSameRentalPremises : Bool
  rebutsOneRenter : Bool
  postponementByAnotherThisYear : Bool
  died : Bool
  timelyFiledWhileLiving : Bool
  diedAfterJanuary1 : Bool
  survivingSpouse : Bool
  spouseFiledWithinPeriod : Bool
  qualifiedSurvivor : Bool
  householdSurvivor : Bool
  survivorsDisagree : Bool

def oncePerHouse (x : HouseholdEntitlement) :=
  if x.ownerClaim then x.claimantSelectedForHousehold
  else !x.anotherSpouseSameRentalPremises || x.rebutsOneRenter

def successor (x : HouseholdEntitlement) : Recipient :=
  if !x.died then .claimant
  else if !x.timelyFiledWhileLiving then
    if x.diedAfterJanuary1 && x.survivingSpouse && x.spouseFiledWithinPeriod then .survivingSpouse else .none
  else if x.survivingSpouse then .survivingSpouse
  else if x.survivorsDisagree then .decisionByFTB
  else if x.qualifiedSurvivor then .chosenQualified
  else if x.householdSurvivor then .chosenHousehold else .review

def recipient (x : HouseholdEntitlement) : Recipient :=
  if x.grossClaim ≤ 500 || x.postponementByAnotherThisYear then .none
  else if x.ownerClaim && x.multipleQualifiedOwnersNotAgreed then .decisionByFTB
  else if !oncePerHouse x then .none else successor x

def toWhom : Article "CA:20542" := ⟨applyAll recipient⟩

def mayWaive (reasonableCause declaresPromptActualUseToExtentFeasibleUnderPerjury : Bool) :=
  reasonableCause && declaresPromptActualUseToExtentFeasibleUnderPerjury

def unpaid : Article "CA:20562" := ⟨applyAll (fun z : Bool × Bool => mayWaive z.1 z.2)⟩

inductive Filing where
  | onTime | controllerExtension | discretion | disability | outside | instructionsDiffer | review
  deriving DecidableEq, Repr, ToJson

def fyEnd (start : Nat) : Date := ⟨start+1,6,30⟩
def october (start : Nat) : Date := ⟨start,10,1⟩
def february (start : Nat) : Date := ⟨start+1,2,10⟩

def fileAssistance (start : Nat) (filed : Date) (preventingMedicalIncapacityEnd : Option Date) : Filing :=
  let end1 := fyEnd start
  let stamp := filed.stamp
  if !filed.valid || preventingMedicalIncapacityEnd.any (fun d => !d.valid) then .review
  else if stamp ≤ end1.stamp then .outside
  else if stamp ≤ (Date.mk (start+1) 10 15).stamp then .onTime
  else if preventingMedicalIncapacityEnd.any (fun stop =>
      stop.stamp ≤ stamp && stamp ≤ (Procedure.months stop 6).stamp && stamp ≤ (fyEnd (start+3)).stamp) then .disability
  else if stamp ≤ (fyEnd (start+1)).stamp then .discretion
  else .outside

/-- None means prompt action after perfecting a defective claim.
    Otherwise return the first and last permissible dates. -/
def ordinaryPaymentWindow (filed : Date) (defective : Bool) : Option (Date × Date) :=
  if defective then none else some (⟨filed.year,7,16⟩,⟨filed.year,11,14⟩)

def byWhen : Article "CA:20563" := ⟨applyAll (fun a : Nat × Date × Option Date × Bool =>
  (fileAssistance a.1 a.2.1 a.2.2.1,ordinaryPaymentWindow a.2.1 a.2.2.2))⟩

structure AssistanceMoney where
  completePerjuryClaimFTBForm : Bool
  legallyAllowable : Nat
  claimantLiabilityFTBLaws : Nat
  jointReturn : Bool
  spouseLiabilityFTBLaws : Nat
  electedOffset : Nat
  qualifyingLienThisFiscalYear : Nat
  appropriatedAvailable : Option Bool

structure SplitAssistance where
  toFTB : Nat
  toLien : Nat
  remaining : Nat
  deriving DecidableEq

def distribute (x : AssistanceMoney) : SplitAssistance :=
  let gross := if 500 < x.legallyAllowable then x.legallyAllowable else 0
  let limit := x.claimantLiabilityFTBLaws + if x.jointReturn then x.spouseLiabilityFTBLaws else 0
  let take := min gross (min x.electedOffset limit)
  let second := min (gross-take) x.qualifyingLienThisFiscalYear
  ⟨take,second,gross-take-second⟩

def payIfFunded (x : AssistanceMoney) :=
  if x.completePerjuryClaimFTBForm && x.appropriatedAvailable == some true then some (distribute x) else none

def computeAssistance : Article "CA:20561" := ⟨direct AssistanceMoney.completePerjuryClaimFTBForm
  (fun x => (distribute x,payIfFunded x))⟩

def reduceLien : Article "CA:20564" := ⟨direct
  (fun x : AssistanceMoney × Bool => x.1.qualifyingLienThisFiscalYear > 0)
  (fun x => ((distribute x.1).toLien, if x.2 then some "FTB notifies Controller to adjust lien" else none))⟩

theorem priority (x : AssistanceMoney) (above : 500 < x.legallyAllowable) :
    let z := distribute x
    z.toFTB+z.toLien+z.remaining = x.legallyAllowable ∧
      (0 < z.remaining → z.toLien = x.qualifyingLienThisFiscalYear) ∧
      (x.jointReturn = false → z.toFTB ≤ x.claimantLiabilityFTBLaws) := by
  cases h : x.jointReturn <;> simp [distribute,above,h] <;> omega

theorem no_money_promised (x : AssistanceMoney) :
    payIfFunded {x with appropriatedAvailable := none} = none ∧
      (x.legallyAllowable ≤ 500 → (distribute x).remaining = 0) := by
  simp [payIfFunded,distribute]; grind

end TaxLaw.Postponement
