import TaxLaw.TaxFreeInterestOnSale
namespace TaxLaw.FinancingLaw
open Lean
open Issue
set_option synthInstance.maxSize 8192
set_option maxRecDepth 100000
theorem tax_on_excluded_gain :
 mortgageNet (couponIncome 24)=some (0,120024,0,100,0,17867,6915,24782) ∧
 mortgageNet (couponIncome 25)=some (0,120025,1,100,125,17992,6915,24907) ∧
 mortgageNet (couponIncome 25 (some ⟨2025,1,1⟩))=some (0,120025,1,80,100,17967,6915,24882) :=
 by decide +kernel
-- Required tests: for §143(a), c,d,e,f,i plus g,h,m(7).
-- For veterans, c,g,i(1),l with analogous cures.
structure Defects where
 noResidenceLevelFailure : Bool
 goodFaithBeforeEachMortgage : Bool
 ownerProceeds : Nat
 passingAtExecution : Nat
 defectsCuredPromptlyAfterDiscovery : Bool
 noIssuerLevelFailure : Bool
 goodFaithInadvertentDespiteReasonableSteps : Bool
 deriving Repr,ToJson,FromJson
def canCure (x : Defects) :=
 (x.noResidenceLevelFailure || (x.goodFaithBeforeEachMortgage && x.defectsCuredPromptlyAfterDiscovery &&
    percentAtLeast 95 x.passingAtExecution x.ownerProceeds)) &&
 (x.noIssuerLevelFailure || x.goodFaithInadvertentDespiteReasonableSteps)
theorem two_types_of_failure (x : Defects) (v : Bool) :
 some (canCure x)=some v ↔ (v ↔
 (¬x.noResidenceLevelFailure → x.goodFaithBeforeEachMortgage ∧ x.defectsCuredPromptlyAfterDiscovery ∧
   20*x.passingAtExecution≥19*x.ownerProceeds ∧ 0<x.ownerProceeds ∧ x.passingAtExecution≤x.ownerProceeds) ∧
 (¬x.noIssuerLevelFailure → x.goodFaithInadvertentDespiteReasonableSteps)) := by
 simp [canCure,percentAtLeast,ExclusionLaw.sameAnswer v];grind

structure Redemption where
 unusedForResidencesAt42MonthsOfOriginalIssue : Nat
 usedForRedemptionByThatDay : Nat
 post42MonthLoanOtherThan148f6A : Bool
 repaymentOutsideTenYearsOfOriginalDate : Bool
 principalRepaymentGroup : Nat
 stillNotRedeemedByEndOfFirstSubsequentSemiannualPeriod : Nat
 deriving Repr,ToJson,FromJson
-- The threshold tests the total amount otherwise subject to
-- redemption, not a shortfall after a partial redemption.
def meetRedemption (x : Redemption) :=
 (x.unusedForResidencesAt42MonthsOfOriginalIssue<250000 || x.usedForRedemptionByThatDay≥x.unusedForResidencesAt42MonthsOfOriginalIssue) && !x.post42MonthLoanOtherThan148f6A &&
 (!x.repaymentOutsideTenYearsOfOriginalDate || x.principalRepaymentGroup<250000 ||
     x.stillNotRedeemedByEndOfFirstSubsequentSemiannualPeriod==0)
theorem timing_and_minimum (x : Redemption) (v : Bool) :
 some (meetRedemption x)=some v ↔ (v ↔ ¬x.post42MonthLoanOtherThan148f6A ∧
 (x.unusedForResidencesAt42MonthsOfOriginalIssue≥250000 → x.usedForRedemptionByThatDay≥x.unusedForResidencesAt42MonthsOfOriginalIssue) ∧
 (x.repaymentOutsideTenYearsOfOriginalDate → x.principalRepaymentGroup≥250000 →
 x.stillNotRedeemedByEndOfFirstSubsequentSemiannualPeriod=0)) := by
 simp [meetRedemption,ExclusionLaw.sameAnswer v];grind
theorem two_mortgage_classes (x : LoanProgram) (v : Alt.Purpose) :
 some (mortgageClass x)=some v ↔
 v∈[.mortgage,.veteranMortgage,.unqualified] ∧
 (v=.mortgage ↔ ¬x.veteran ∧ ¬x.privateBusinessTests ∧ x.issuedByStateOrPoliticalSubdivision ∧
 x.ordinaryProceedsUsedForOwnerOccupancy ∧ x.repaymentAndTimingRules ∧ x.additionalProgramTestsAfterCures) ∧
 (v=.veteranMortgage ↔ x.veteran ∧ ¬x.privateBusinessTests ∧ x.securedByState ∧
 x.additionalProgramTestsAfterCures ∧ 0<x.netProceeds ∧ x.qualifiedVeteranUse≤x.netProceeds ∧
 20*x.qualifiedVeteranUse≥19*x.netProceeds) := by
 simp [mortgageClass,percentAtLeast];grind
end TaxLaw.FinancingLaw
