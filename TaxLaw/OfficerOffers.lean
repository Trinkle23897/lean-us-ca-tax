import TaxLaw.StateOffer
namespace TaxLaw.TraderRights
open Lean
def caOic (q : StateOffer) : Except String Bargain := do
  if q.year != 2025 || q.offeredCents > q.finalCoveredDebtCents ||
     q.taxReductionCents > q.taxAndPenaltyReductionCents ||
     q.taxAndPenaltyReductionCents > q.finalCoveredDebtCents-q.offeredCents ||
     (agency q != .ftbOnJointRecommendation && q.jointRecommendationToFTBDaysAgo.isSome) ||
     (agency q == .ftbOnJointRecommendation && q.timelyDecisionByRightAuthority.isSome &&
         q.jointRecommendationToFTBDaysAgo.isNone) ||
     (!permitted q && q.timelyDecisionByRightAuthority == some .approve) then
    throw "Check the decision-maker, proper reduction amounts and whether a valid joint recommendation was submitted."
  return bargain q
def incomeOic (elapsed : Option Nat) : StateOffer :=
  ⟨2025,true,5000000,1800000,3000000,3120000,true,true,true,.successor6811,false,false,
    elapsed,none,true,false,false,false⟩
def salesOic (repeatCase : Bool) : StateOffer :=
  {incomeOic none with
    income := false
    previouslySimilarOrAssociatedUnderC3 := repeatCase
    timelyDecisionByRightAuthority := if repeatCase then none else some .approve}
def salesAwait : StateOffer := {salesOic false with timelyDecisionByRightAuthority := none}
theorem other_debtor (q : StateOffer) (accepted : granted (complete q))
    (joint : q.otherLiableSpouseOrSalesCoDebtor) (h : q.offeredCents ≤ q.finalCoveredDebtCents) :
    (bargain q).remainingForOthersCents.getD 0 + q.offeredCents = q.finalCoveredDebtCents := by
  simp [bargain,accepted,joint,h]
end TaxLaw.TraderRights
