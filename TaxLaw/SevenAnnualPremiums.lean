import TaxLaw.PayrollReportsAndPowers
namespace TaxLaw.DefinitionLaw
open Lean
structure AnnualTest where
  firstCoverageMonth : California.Date
  observed : California.Date
  assumptionsAtIssueUnder7702b2eNoBurialFirstYearDeathBenefitThroughMaturity : Bool
  smallContractAndNetLevelPremium : SmallPolicy
  annualPremiumsDueToDate : Nat
  adjustedPaymentsToDate : Nat
  noOtherAdjustments : Bool
  deriving Repr,ToJson,FromJson
def yearFor (p : AnnualTest) := contractNumber p.firstCoverageMonth p.observed
def sevenFacts (p : AnnualTest) :=
 p.firstCoverageMonth.day==1 && p.firstCoverageMonth.valid && p.observed.valid &&
 p.firstCoverageMonth.stamp≤p.observed.stamp &&
 p.annualPremiumsDueToDate≤min (yearFor p) 7 &&
 p.assumptionsAtIssueUnder7702b2eNoBurialFirstYearDeathBenefitThroughMaturity && p.noOtherAdjustments
def annualPremiums (p : AnnualTest) : Option (Nat × Bool) :=
 if sevenFacts p then
  let due:=p.annualPremiumsDueToDate * adjustmentSeven p.smallContractAndNetLevelPremium
  some (due, yearFor p ≤ 7 && p.adjustedPaymentsToDate > due) else none
theorem within_first_seven (p : AnnualTest) (v : Nat × Bool) :
 annualPremiums p=some v ↔ sevenFacts p ∧
 v.1=p.annualPremiumsDueToDate * adjustmentSeven p.smallContractAndNetLevelPremium ∧
 (v.2=true ↔ monthsSince p.firstCoverageMonth p.observed<84 ∧ v.1<p.adjustedPaymentsToDate) := by
 have y : yearFor p≤7 ↔ monthsSince p.firstCoverageMonth p.observed<84 := by
   unfold yearFor contractNumber;omega
 rw [←y]
 cases v;unfold annualPremiums;grind
def premiumsDue (month : Nat) : AnnualTest :=
 ⟨⟨2018,4,1⟩,⟨2025,month,1⟩,true,⟨10000,7,800⟩,7,6126,true⟩
end TaxLaw.DefinitionLaw
