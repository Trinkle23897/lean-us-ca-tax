import TaxLaw.AirportShares
namespace TaxLaw.Local
open SourceReading Procedure Merchants Lean
structure Ordinance where
  extraSalesUse : Bool
  motorFuel99500or9501 : Bool
  districtTaxAdministeredPart16 : Bool
  predominantlyInnkeeperAndGuest : Bool
  guestAndInviteeOnlyFoodOrDrink : Bool
  uniformCostIncludedInPrice : Bool
  foodSubjectToPartOneAndOccupancy : Bool
  allocationSeparatelyRecordedAndSupplied : Bool
  compliantNoticeSent : Date
  curedWithinNotice : Bool
  causeRemovedAndNewContractExecuted : Option Date
  deriving FromJson, ToJson, Repr
-- Test one additional levy at a time.
def lodging (x : Ordinance) :=
  x.predominantlyInnkeeperAndGuest && x.guestAndInviteeOnlyFoodOrDrink &&
  x.uniformCostIncludedInPrice && x.foodSubjectToPartOneAndOccupancy && x.allocationSeparatelyRecordedAndSupplied
def saved (x : Ordinance) := x.motorFuel99500or9501 || x.districtTaxAdministeredPart16
def discontinue (newVersion : Bool) (x : Ordinance) := !saved x &&
  (x.extraSalesUse || (newVersion && lodging x))
structure Action where
  writtenTerminationRequired : Bool
  earliestUncuredEffective : Option Date
  earliestResumption : Option Date
  deriving ToJson, Repr, DecidableEq
def terminate (newVersion : Bool) (x : Ordinance) : Action :=
  let endIt := discontinue newVersion x
  if !endIt || x.curedWithinNotice then ⟨endIt,none,none⟩
  else ⟨true, some (qOnAfter (California.Statute.plusDays 30 x.compliantNoticeSent)),
    x.causeRemovedAndNewContractExecuted.map qNext⟩
def oldTermination : Article "CA:7203.5" := ⟨onFacts (terminate false)⟩
def termination : Article "CA:7203.5" := ⟨onFacts (terminate true)⟩
def continueMotor : Article "CA:7210" := ⟨direct Ordinance.motorFuel99500or9501 (fun _ => true)⟩
def continueDistrict : Article "CA:7211" := ⟨direct Ordinance.districtTaxAdministeredPart16 (fun _ => true)⟩
theorem allowed_addition (x : Ordinance) (v : Bool) (h : saved x) :
    terminate v x = ⟨false,none,none⟩ := by simp [terminate,discontinue,h]
def monthlyPrep (prior incurredBilled : Nat) := min incurredBilled (57000000-prior)
def agencyPreparations : Article "CA:7212" := ⟨onFacts (fun c : Nat × Nat =>
  (monthlyPrep c.1 c.2,"Final dispute resolution by Finance. No required return upon invalidity."))⟩
def transfers : Article "CA:7204" :=
  ⟨onFacts (fun promptAndCountInQuarter : Bool × Nat => promptAndCountInQuarter.1 && promptAndCountInQuarter.2 ≥ 2)⟩
def redistribute (allocation discovery : Date) := civilDay discovery ≥ civilDay allocation &&
  qIndex allocation + 2 ≥ qIndex discovery
def errorCorrection : Article "CA:7209" :=
  ⟨direct (fun improperDates : Date × Date => redistribute improperDates.1 improperDates.2)
    (fun _ => "May redistribute wrongly directed tax, penalty and interest")⟩
structure Deduction where
  quarterlyTaxesCents : Nat
  agencyShareRefundOneTaxpayerCents : Nat
  removed : Date
  requested : Option Date
  harmsRecipientOrOtherRemittance : Bool
  boardQuarters : Nat
  ordinaryProgram : Bool
  deriving ToJson, FromJson, Repr
def portionFifthCents (x : Deduction) :=
  5*x.agencyShareRefundOneTaxpayerCents - max 25000000 x.quarterlyTaxesCents
def timelyOffset (x : Deduction) := x.requested.any fun d =>
  civilDay x.removed ≤ civilDay d && civilDay d ≤ civilDay (months x.removed 3)
structure Offset where
  availableFifthCents : Nat
  retransmitFifthCents : Nat
  recoveryQuarters : Nat
  deriving ToJson, Repr, DecidableEq
def offset (x : Deduction) : Offset :=
  let p := portionFifthCents x
  if p > 0 && timelyOffset x && !x.harmsRecipientOrOtherRemittance then ⟨p,p,x.boardQuarters⟩ else ⟨p,0,0⟩
def quartersOK (x : Deduction) := 2 ≤ x.boardQuarters && x.boardQuarters ≤ 8
def offsetShare : Article "CA:7204.1" := ⟨direct (fun x => x.ordinaryProgram && quartersOK x) offset⟩
theorem taxpayer_priority (x : Deduction) (h : x.harmsRecipientOrOtherRemittance) :
    (offset x).retransmitFifthCents = 0 := by simp [offset,h]
theorem hurdle (x : Deduction) : portionFifthCents x > 0 ↔
    x.agencyShareRefundOneTaxpayerCents > 5000000 ∧
    5*x.agencyShareRefundOneTaxpayerCents > x.quarterlyTaxesCents := by
  unfold portionFifthCents; omega
def deferRefund (x : Deduction) : Except String Offset := do
  if !x.ordinaryProgram || !quartersOK x || !x.removed.valid2025 || x.requested.any (fun d => !d.valid) then
    throw "Check ordinary program excluding Aerospace, dates and board determination of two to eight quarters."
  return offset x
def requestedDay (n : Nat) (harm : Bool) : Deduction :=
  ⟨60000000,15000000,⟨2025,6,18⟩,some ⟨2025,9,n⟩,harm,4,true⟩
-- Historical settlement amount X as an exact numerator and denominator.
def aerospace : Article "CA:7204.2" :=
  ⟨direct (fun p : Nat × Nat × Nat => p.1 ≤ p.2.1 && p.2.1 > 0)
    (fun contractorTotalSettled => (contractorTotalSettled.1*contractorTotalSettled.2.2,contractorTotalSettled.2.1))⟩
def adminCosts : Article "CA:7204.3" :=
  ⟨onFacts (fun approved4CAndRevisionsActualAndRecoveredTwoPrior : Nat × Nat × Nat =>
    let (cost,actual,recovered) := approved4CAndRevisionsActualAndRecoveredTwoPrior
    ((cost : Int) + actual - recovered,4))⟩
def transportAdmin : Article "CA:7204.4" :=
  ⟨onFacts (fun countyCollectedAndBudgetActAmounts : Nat × Nat =>
     (countyCollectedAndBudgetActAmounts.1 : Int) - countyCollectedAndBudgetActAmounts.2)⟩
end TaxLaw.Local
