import TaxLaw.SettleDispute
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants Lean
inductive Authority where
  | jointOfficersOrDelegates | delegatedJointOfficers | ftbOnJointRecommendation | departmentDirectorOrDelegate
  deriving ToJson, Repr, DecidableEq
def incomeAuthority (reductionCents : Nat) (byResolution : Bool) : Authority :=
  if reductionCents ≤ 750000 then .jointOfficersOrDelegates
  else if byResolution && reductionCents < 1000000 then .delegatedJointOfficers else .ftbOnJointRecommendation
inductive Business where
  | disconnectedClosedOrSold
  | continuingCollected
  | specifiedAssessmentNoCollectionEvidence
  | successor6811
  | specifiedConsumerUseAssessmentNo6066
  deriving ToJson, FromJson, Repr, DecidableEq
structure StateOffer where
  year : Nat
  income : Bool
  finalCoveredDebtCents : Nat
  offeredCents : Nat
  taxReductionCents : Nat
  taxAndPenaltyReductionCents : Nat
  presentMaximum : Bool
  noReasonableIncreaseProspects : Bool
  stateInterestFound : Bool
  kind : Business
  previouslySimilarOrAssociatedUnderC3 : Bool
  ftbDelegatedByResolution : Bool
  jointRecommendationToFTBDaysAgo : Option Nat
  timelyDecisionByRightAuthority : Option Vote
  otherLiableSpouseOrSalesCoDebtor : Bool
  concealmentOrRecordFinding : Bool
  termsBroken : Bool
  ftbLaterDefaultDespiteTwentyDayNotice : Bool
  deriving ToJson, FromJson, Repr
def exceptionKind (kind : Business) :=
  kind != .disconnectedClosedOrSold && kind != .continuingCollected
def agency (x : StateOffer) :=
  if x.income then incomeAuthority x.taxReductionCents x.ftbDelegatedByResolution else .departmentDirectorOrDelegate
def permitted (x : StateOffer) :=
  x.presentMaximum && x.noReasonableIncreaseProspects && x.stateInterestFound &&
    (x.income || x.kind == .disconnectedClosedOrSold ||
       (x.year < 2028 && exceptionKind x.kind && !x.previouslySimilarOrAssociatedUnderC3))
def complete (x : StateOffer) :=
  if agency x == .ftbOnJointRecommendation then
    action (permitted x) x.jointRecommendationToFTBDaysAgo
      (if x.jointRecommendationToFTBDaysAgo.isSome then x.timelyDecisionByRightAuthority else none)
  else action (permitted x) none x.timelyDecisionByRightAuthority
structure Bargain where
  official : Authority
  approval : Action
  remainingForOthersCents : Option Nat
  publicRecordAtLeastMonths : Nat
  specialFutureComplianceMaxYears : Nat
  rescissionAuthorizedHere : Bool
  deriving ToJson, Repr, DecidableEq
def bargain (q : StateOffer) : Bargain :=
  let a := complete q
  let yes := granted a
  ⟨agency q,a,
    if q.otherLiableSpouseOrSalesCoDebtor then
      some (q.finalCoveredDebtCents - if yes then q.offeredCents else 0) else none,
    if yes && q.taxAndPenaltyReductionCents > 50000 then 12 else 0,
    if yes && !q.income && exceptionKind q.kind then 5 else 0,
    yes && (q.concealmentOrRecordFinding || q.termsBroken || q.income && q.ftbLaterDefaultDespiteTwentyDayNotice)⟩
def ftbOffer : Article "CA:19443" := ⟨direct StateOffer.income bargain⟩
def compromiseExpanded : Article "CA:7093.6" :=
  ⟨direct (fun x => !x.income && 2023 ≤ x.year && x.year < 2028) bargain⟩
def compromiseRestricted : Article "CA:7093.6" :=
  ⟨direct (fun x => !x.income && x.year ≥ 2028) bargain⟩
theorem no_sales_acceptance_by_delay (q : StateOffer) (sales : q.income = false) :
    complete q ≠ .deemed := by
  simp [complete,agency,sales]; intro h
  have := silence_requires_submission _ _ _ h; grind
theorem no_expansion_after_sunset (q : StateOffer)
    (future : q.year ≥ 2028) (sales : q.income = false) (special : exceptionKind q.kind) :
    permitted q = false := by simp only [permitted,exceptionKind] at *; grind
end TaxLaw.TraderRights
