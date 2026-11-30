import TaxLaw.PaymentChoices
import TaxLaw.ExciseInterest
import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive CarrybackAuthority where
  | secretary | ftb | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure DeferralCharge where
  assessed : Date
  noticeAndDemand : Option Date
  deficiency : Bool
  -- A nondeficiency charge is assessed interest or an addition to tax.
  assessedCents : Nat
  paidBeforeStatementCents : Nat
  deriving Repr, ToJson, FromJson
def matureDeferralCharge (date : Date) (q : DeferralCharge) :=
  q.noticeAndDemand.any (fun d => civilDay d+10 < civilDay date)
def paidOrDueCharge (date : Date) (q : DeferralCharge) :=
  if matureDeferralCharge date q then q.assessedCents
  else q.paidBeforeStatementCents
structure LossExtensionRequest where
  corporation : Bool
  part11 : Bool
  precedingStart : Date
  precedingEnd : Date
  lossStarts : Date
  lossEnds : Date
  filed : Date
  lossReturnDueWithExtensions : Date
  submittedTo : CarrybackAuthority
  prescribedTimeMannerAndForm : Bool
  expectsCarryback24416 : Bool
  estimatedNolCents : Nat
  absorbedBySecondPriorYearCents : Nat
  carriedToPrecedingYearCents : Nat
  includesReasonsFactsSupportingData : Bool
  includesReductionComputation : Bool
  identifiesTaxAndPortion : Bool
  includesOtherRequiredInformation : Bool
  receiptRequested : Bool
  -- Prior-year return and separate assessed amounts for the designated tax.
  shownCents : Nat
  shownPaidOrDueBeforeFilingCents : Nat
  assessed : List DeferralCharge
  -- Amounts still in the unpaid base previously terminated under (e) or (f).
  previouslyTerminatedInBaseCents : Nat
  -- Section 1314(a) computation for the affected year, exclusive of interest.
  adjustedTaxShown6211Cents : Nat
  previouslyCollectedDeficiencyWithoutAssessmentCents : Nat
  priorRebatesCents : Nat
  recomputedTaxAfterLossCents : Nat
  statedReductionCents : Nat
  assignedToOtherExtensionsCents : Nat
  requestedCents : Nat
  previousStatementOutstandingCents : Nat
  materialErrorOrUnreasonablenessFoundCents : Nat
  jeopardyFindingBy : Option CarrybackAuthority
  reportMadeOrRequiredInEitherYear : Bool
  combinedRegulatoryMaximumCents : Option Nat
  deriving Repr, ToJson, FromJson

def carrybackPerYearCap (x : LossExtensionRequest) :=
  let year := x.lossStarts.year
  x.estimatedNolCents * (if year == 2013 then 50 else if year == 2014 then 75 else 100) / 100
def carrybackToYearLimit (x : LossExtensionRequest) :=
  let year := x.lossStarts.year
  if year < 2013 || year ≥ 2019 || x.precedingStart.year < 2011 then 0
  else min (x.estimatedNolCents-x.absorbedBySecondPriorYearCents) (carrybackPerYearCap x)
def priorDeferralCharges (x : LossExtensionRequest) :=
  x.assessed.filter (fun q => q.assessed.stamp < x.filed.stamp)
def priorLossTax (x : LossExtensionRequest) :=
  let prior := (priorDeferralCharges x).filter (·.deficiency)
  x.adjustedTaxShown6211Cents + (prior.map (·.assessedCents)).sum +
    x.previouslyCollectedDeficiencyWithoutAssessmentCents - x.priorRebatesCents
def lossRequestDates (x : LossExtensionRequest) :=
  [x.precedingStart,x.precedingEnd,x.lossStarts,x.lossEnds,x.filed,x.lossReturnDueWithExtensions].all Date.valid &&
    x.precedingStart.stamp ≤ x.precedingEnd.stamp &&
    civilDay x.precedingEnd + 1 == civilDay x.lossStarts &&
    x.lossStarts.stamp ≤ x.filed.stamp && x.filed.stamp ≤ x.lossEnds.stamp &&
    x.lossEnds.stamp ≤ x.lossReturnDueWithExtensions.stamp &&
    x.assessed.all (fun q => q.assessed.valid &&
      q.noticeAndDemand.all (fun d => d.valid && q.assessed.stamp ≤ d.stamp) &&
      q.paidBeforeStatementCents ≤ q.assessedCents)
def lossStatementComplete (x : LossExtensionRequest) :=
  x.submittedTo != .other && x.prescribedTimeMannerAndForm && x.expectsCarryback24416 &&
    x.absorbedBySecondPriorYearCents ≤ carrybackPerYearCap x &&
    x.carriedToPrecedingYearCents > 0 && x.carriedToPrecedingYearCents ≤ carrybackToYearLimit x &&
    x.includesReasonsFactsSupportingData && x.includesReductionComputation &&
    x.includesOtherRequiredInformation && x.identifiesTaxAndPortion &&
    x.statedReductionCents == priorLossTax x - x.recomputedTaxAfterLossCents
def statementExtensionCents (x : LossExtensionRequest) : Option Nat := do
  guard (x.corporation && x.part11 && lossRequestDates x && lossStatementComplete x)
  let cap ← if x.reportMadeOrRequiredInEitherYear then x.combinedRegulatoryMaximumCents else some x.requestedCents
  let charges := priorDeferralCharges x
  let extra := (charges.map (·.assessedCents)).sum
  let excluded := x.shownPaidOrDueBeforeFilingCents +
    (charges.map (paidOrDueCharge x.filed)).sum + x.previouslyTerminatedInBaseCents
  guard (x.shownPaidOrDueBeforeFilingCents ≤ x.shownCents && excluded ≤ x.shownCents+extra &&
         x.assignedToOtherExtensionsCents ≤ x.statedReductionCents)
  let proposal : Additions.LossProposal :=
    ⟨x.lossStarts.year,true,x.shownCents,extra,excluded,
      x.statedReductionCents-x.assignedToOtherExtensionsCents,0,false⟩
  return min (Additions.extendedTax false proposal) (min x.requestedCents cap)
def examinedExtensionCents (x : LossExtensionRequest) :=
  (statementExtensionCents x).map (· - x.materialErrorOrUnreasonablenessFoundCents)
def terminatedForErrorOrReplacement (x : LossExtensionRequest) :=
  (statementExtensionCents x).map fun n =>
    x.previousStatementOutstandingCents - n + min n x.materialErrorOrUnreasonablenessFoundCents
def endangeredCarryback (x : LossExtensionRequest) :=
  x.jeopardyFindingBy.any (· != .other) && (examinedExtensionCents x).any (· > 0)
def lossExtensionCents (x : LossExtensionRequest) : Nat :=
  if endangeredCarryback x then 0 else (examinedExtensionCents x).getD 0
def lossExtensionRows (src : String) (x : LossExtensionRequest) : Plan Effect :=
  let considered := x.corporation && x.part11 && x.lossStarts.valid && x.lossStarts.year < 2019
  let valid := (statementExtensionCents x).isSome
  let live := lossExtensionCents x
  let returnToDue := (terminatedForErrorOrReplacement x).getD 0
  let jeopardy := endangeredCarryback x
  ⟨src,[
    [clause valid False (.cents live),
     clause valid False (.instruction "The statement replaces the previous one. The remainder is due on its ordinary schedule. Examination is discretionary."),
     clause (returnToDue > 0) False (.instruction "Restore the original due date for portions terminated on replacement or examination for clear material error or unreasonableness. Never extend these portions again."),
     clause (returnToDue > 0) False (.cents returnToDue),
     clause ((considered && !valid) || !x.lossStarts.valid) False
        (.review "Check the statement, preceding return, paid or due amounts, prior terminations and applicable regulatory limits.")],
    [clause (considered && x.submittedTo != .other) False (.instruction "The Secretary or the FTB administers the statement."),
     clause (considered && x.submittedTo != .other && x.receiptRequested && x.filed.valid) False
       (.instruction "Furnish a receipt showing the filing date.")],
    directRow valid "The payment extension concerns Part 11 tax for the immediately preceding taxable year.",
    [clause considered False (.instruction "Apply section 24416 to the expected loss and state the supporting facts and resulting tax reduction."),
     clause considered False (.cents (carrybackToYearLimit x))],
    [clause (live > 0) False (.deadline (ElectronicExcise.monthEnd x.lossReturnDueWithExtensions)),
     clause valid False (.instruction "A tentative carryback application does not alter this expiration date.")],
    [clause jeopardy False (.cents ((examinedExtensionCents x).getD 0))],
    directRow jeopardy "The Secretary or FTB must immediately terminate the extension for jeopardy.",
    directRow jeopardy "The Secretary or FTB must give notice and demand payment.",
    directRow (considered && x.reportMadeOrRequiredInEitherYear)
      "Apply the prescribed conditions, limits and exceptions for combined reports made or required in either year.",
    directRow (x.lossStarts.valid && x.lossStarts.year ≥ 2019) "The loss year is outside section 19131.5."]⟩
def expectedLossExtension : LossExtensionRequest :=
  ⟨true,true,⟨2017,1,1⟩,⟨2017,12,31⟩,⟨2018,1,1⟩,⟨2018,12,31⟩,⟨2018,4,2⟩,⟨2019,4,15⟩,
   .ftb,true,true,1000000,100000,900000,true,true,true,true,true,
   100000,100000,[⟨⟨2018,3,23⟩,some ⟨2018,3,23⟩,true,10000,0⟩],
   500,100000,0,0,90000,20000,0,9400,9500,100,none,true,some 20000⟩
theorem demand_cutoff_and_loss_termination :
    lossExtensionCents expectedLossExtension = 9300 ∧
    terminatedForErrorOrReplacement expectedLossExtension = some 200 ∧
    lossExtensionCents {expectedLossExtension with jeopardyFindingBy := some .ftb} = 0 ∧
    statementExtensionCents {expectedLossExtension with
      filed := ⟨2018,4,3⟩, previouslyTerminatedInBaseCents := 0} = some 0 :=
  by decide +kernel
theorem no_modern_loss_extension (x : LossExtensionRequest) (h : x.lossStarts.year ≥ 2019) :
    carrybackToYearLimit x = 0 := by simp [carrybackToYearLimit,h]
end TaxLaw.StateProcedureLaw
