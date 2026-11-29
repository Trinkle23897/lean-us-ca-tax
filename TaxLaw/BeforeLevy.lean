import TaxLaw.TaxDelivery
namespace TaxLaw.TraderRights
open Lean Procedure SourceReading Merchants
structure ProcessNotice where
  federal : Bool
  jeopardy : Bool
  specifiedUSRefundEmploymentOrContractorLevy : Bool
  firstLevy : Date
  properPriorNotice : Option Date
  moreThanSixMonthAbeyanceCoveredFTB : Bool
  freshMailAfterAbeyance : Bool
  qualifyingReviewRequestedInTime : Bool
  usedEarlierPeriodReview : Bool
  reviewerPreviouslyInvolved : Bool
  taxpayerWaivedImpartiality : Bool
  pendingReview : Bool
  pendingUSAppeal : Bool
  courtGoodCauseAndLiabilityNotAtIssue : Bool
  finalDeterminationForClock : Option Date
  deriving ToJson, FromJson, Repr
def urgent (q : ProcessNotice) :=
  q.jeopardy || q.federal && q.specifiedUSRefundEmploymentOrContractorLevy
def noticePass (q : ProcessNotice) :=
  q.properPriorNotice.any (fun d => civilDay d + 30 ≤ civilDay q.firstLevy) &&
    (q.federal || !q.moreThanSixMonthAbeyanceCoveredFTB || q.freshMailAfterAbeyance)
structure Rights where
  satisfiesPreliminaryRule : Bool
  reasonablePostLevyOpportunityInstead : Bool
  ordinaryRequestedReview : Bool
  reviewerPasses : Bool
  levySuspendedHere : Bool
  earliestRelevantPeriodCanExpire : Option Date
  deriving ToJson, Repr, DecidableEq
def treatment (q : ProcessNotice) : Rights :=
  let special := urgent q
  let reviewing := !special && q.qualifyingReviewRequestedInTime && !q.usedEarlierPeriodReview
  let hold := reviewing && (q.pendingReview || q.federal && q.pendingUSAppeal &&
      !q.courtGoodCauseAndLiabilityNotAtIssue)
  ⟨special || noticePass q,special,reviewing,!q.reviewerPreviouslyInvolved || q.taxpayerWaivedImpartiality,
   hold,if reviewing then q.finalDeterminationForClock.map (California.Statute.plusDays (if q.federal then 90 else 15))
        else none⟩
def federalBefore : Article "US:6330" := ⟨direct ProcessNotice.federal treatment⟩
def stateBefore : Article "CA:21015.5" := ⟨direct (fun x => !x.federal) treatment⟩
def federalAfter : Article "US:6320" :=
  ⟨onFacts (fun lienRecorded_holidays : Date × List Date =>
    (businessAfter lienRecorded_holidays.1 5 lienRecorded_holidays.2).map fun d =>
      (d,California.Statute.plusDays 1 d,California.Statute.plusDays 30 d))⟩
theorem reasonable_review (q : ProcessNotice) (exception : urgent q) :
    (treatment q).reasonablePostLevyOpportunityInstead ∧ !(treatment q).ordinaryRequestedReview := by
  simp [treatment,exception]
def processLevy (x : ProcessNotice) : Except String Rights := do
  if !x.firstLevy.valid2025 || x.properPriorNotice.any (fun d => !d.valid) ||
    x.finalDeterminationForClock.any (fun d => !d.valid) ||
    (x.finalDeterminationForClock.isSome && (x.pendingReview || x.pendingUSAppeal)) ||
    (x.pendingUSAppeal && !x.federal) then
    throw "Confirm dates, agency, first levy, status and whether the same review has reached finality."
  return treatment x
def reviewed (federal final : Bool) : ProcessNotice :=
  ⟨federal,false,false,⟨2025,9,10⟩,some ⟨2025,6,5⟩,false,false,true,false,
    false,false,!final,false,false,if final then some ⟨2025,9,3⟩ else none⟩
end TaxLaw.TraderRights
