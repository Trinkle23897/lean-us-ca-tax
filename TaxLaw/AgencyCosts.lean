import TaxLaw.ReleaseClocks
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants Lean
structure FeeItem where
  afterSpecifiedNoticeOrRefundEvent : Bool
  unreasonableIssue : Bool
  reasonableCents : Nat
  actualCents : Nat
  nominalOrFreeAwardToAdvocateOrEmployer : Bool
structure StaffFees where
  final : Date
  filed : Date
  claimedAndFoundUnreasonableConsideringJustification : Bool
  ftbAppealAlreadyResolvedBeforeWrittenPosition : Bool
  ftbIgnoredGuidance : Bool
  awardDecided : Option Nat
  items : List FeeItem
def supported (income : Bool) (q : FeeItem) :=
  if q.afterSpecifiedNoticeOrRefundEvent && q.unreasonableIssue then
    if income && q.nominalOrFreeAwardToAdvocateOrEmployer then q.reasonableCents
    else min q.reasonableCents q.actualCents
  else 0
def eligibleFees (income : Bool) (x : StaffFees) :=
  x.claimedAndFoundUnreasonableConsideringJustification &&
   if income then !x.ftbAppealAlreadyResolvedBeforeWrittenPosition else
   (x.filed.stamp ≥ 19990101 && withinMonths x.final 12 x.filed && x.awardDecided.isSome)
def awarded (income : Bool) (x : StaffFees) :=
  let limit := (x.items.map (supported income)).sum
  (income && x.ftbIgnoredGuidance,eligibleFees income x,limit,
   if eligibleFees income x then x.awardDecided.map (min limit) else none,
   "Proposed award public at least ten days before effect. FTB adverse presumption rebuttable.")
def expenseSales : Article "CA:7091" := ⟨onFacts (awarded false)⟩
def expenseIncome : Article "CA:21013" := ⟨onFacts (awarded true)⟩
structure Demand where
  jeopardy : Bool
  liabilityCents : Nat
  saleCostsCents : Nat
  advocateWelfareFinding : Bool
  noLongerInJeopardy : Bool
  receivedAmount : Nat
  afterReceiptDays : Nat
  applicableAdjustedLimit : Nat
  sameMonthPriorReturnedCents : Nat
  writtenExemptionNoticeGiven : Bool
def maxRefund (q : Demand) :=
  if q.advocateWelfareFinding && (!q.jeopardy || q.noLongerInJeopardy) && q.afterReceiptDays ≤ 90 then
    min q.receivedAmount (q.applicableAdjustedLimit-q.sameMonthPriorReturnedCents) else 0
def forcedRelease : Article "CA:7094" :=
  ⟨onFacts (fun q : Demand =>
     (!q.jeopardy && q.saleCostsCents > q.liabilityCents,!q.jeopardy && q.advocateWelfareFinding,
       maxRefund q,!q.jeopardy && !q.writtenExemptionNoticeGiven))⟩
structure IncomeLevy where
  common : Demand
  appropriateOrNoReasonableReductionOrProceduralError : Bool
  orderOfAdvocate : Bool
  agreedInstallments : Bool
  agreementAllowsLevy : Bool
  releaseFacilitatesOrJointBestInterests : Bool
  salaryAgreedNotCollectible : Bool
  discharged16301_6AndUnsatisfied : Bool
def releaseSalary : Article "CA:21016" :=
  ⟨direct (fun q : IncomeLevy => !q.common.jeopardy) (fun q =>
    (q.appropriateOrNoReasonableReductionOrProceduralError ||
       q.common.saleCostsCents > q.common.liabilityCents || q.orderOfAdvocate && q.common.advocateWelfareFinding ||
       q.agreedInstallments && !q.agreementAllowsLevy || q.releaseFacilitatesOrJointBestInterests ||
       q.salaryAgreedNotCollectible && !q.discharged16301_6AndUnsatisfied,
     !q.common.writtenExemptionNoticeGiven))⟩
def inflation : Article "CA:21017" :=
  ⟨onFacts (fun adjustedThenNow : Nat × Nat => decide (adjustedThenNow.2*100 > 105*adjustedThenNow.1))⟩
structure ErrorFee where
  levyCollectionOrProcessBoardFaultDirectUnrelatedBusinessCost : Bool
  informedOrBoardWaivedForCause : Bool
  elapsed : Nat
  boardExtendedAndTimely : Bool
  unreimbursedPaid : Nat
  customary : Nat
def thirdParty : Article "CA:21018" :=
  ⟨direct (fun x : ErrorFee => x.levyCollectionOrProcessBoardFaultDirectUnrelatedBusinessCost &&
    x.informedOrBoardWaivedForCause && (x.elapsed ≤ 90 || x.boardExtendedAndTimely))
    (fun x => (min x.unreimbursedPaid x.customary,"May reimburse. Reply in 30 days. Give written reasons for denial."))⟩
theorem returned_limit (q : Demand) :
    maxRefund q ≤ q.applicableAdjustedLimit-q.sameMonthPriorReturnedCents ∧
    maxRefund q ≤ q.receivedAmount := by unfold maxRefund; split <;> omega
end TaxLaw.TraderRights
