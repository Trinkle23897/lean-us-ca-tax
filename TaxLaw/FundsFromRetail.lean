import TaxLaw.RetailResponsibility
namespace TaxLaw.RetailExcise
open SourceReading Procedure Merchants Lean
/-- Exact allocation numerators with denominator five, avoiding an invented rounding priority. -/
def fifths (residual : Nat) := (3*residual,residual,residual)
theorem allocations_exhausted (n : Nat) :
 (fifths n).1+(fifths n).2.1+(fifths n).2.2 = 5*n := by simp [fifths]; omega
def fillGap (limit unused gap : Nat) := min (limit-unused) gap
theorem cumulative_ceiling (spent shortage : Nat) (h : spent≤150000000) :
 spent+fillGap 150000000 spent shortage ≤ 150000000 := by unfold fillGap; omega
def report_34017 : Article "CA:34017" :=
  ⟨CivicProperty.institution "LAO must report rate recommendations and public objectives to Legislature by January 1, 2020."⟩
def special_34018 : Article "CA:34018" :=
  ⟨onFacts (fun q : Int × Int × Int =>
    let (collected,refunds,interestAndDividends) := q
    (collected-refunds+interestAndDividends,false,true))⟩
def costs_34019 : Article "CA:34019" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (fyStart,taxRevenue,reasonableCosts,residualAfterABCDEDollars) := q
    (min reasonableCosts (taxRevenue/25), min 5 (fyStart-2017)*10000000, fifths residualAfterABCDEDollars))⟩
def topUp_34019_01 : Article "CA:34019.01" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (start,afterABCDE,gapToBaseline,retainedAndInterest) := q
    (if start≥2021 && start≤2023 then some (California.Date.mk (start+1) 11 1,min afterABCDE gapToBaseline) else none,20260101,fifths retainedAndInterest))⟩
def general_34019_1 : Article "CA:34019.1" :=
  ⟨onFacts (fun q : Nat × Bool × Nat × Nat =>
    let (fyStart,orderByFinance,previouslyUsedDollars,remainingBaselineGapDollars) := q
    if (fyStart==2023 || fyStart==2024) && orderByFinance then fillGap 150000000 previouslyUsedDollars remainingBaselineGapDollars else 0)⟩
def outsourcing_34019_5 : Article "CA:34019.5" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (dhcsContract,implementsF1) := q
    if dhcsContract && implementsF1 then some ([14825,19130,10100],true,true) else none)⟩
def audit_34020 : Article "CA:34020" :=
  ⟨CivicProperty.institution "Controller must periodically audit the special fund for lawful use and accounting."⟩
def industry_34020_1 : Article "CA:34020.1" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (consultedFinanceCdtfa,eightMinimumSubjects,reported) := q
    consultedFinanceCdtfa && eightMinimumSubjects && reported.stamp≤20250301)⟩
def county_34021_5 : Article "CA:34021.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (authorizedActivity,licensed,specified,voterRequirementMet,inCounty,countywide,unincorporated,additionalSalesOrUse) := q
    authorizedActivity && licensed && specified && voterRequirementMet && inCounty && (countywide || unincorporated) && !additionalSalesOrUse)⟩
end TaxLaw.RetailExcise
