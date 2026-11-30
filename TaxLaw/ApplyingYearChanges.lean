import TaxLaw.ShortYearRefundAndTax

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive YearAndTimingEntry where
  | sec17551 (facts : CarryLaw.AccountingRule × Bool × CarryLaw.PlanAmounts)
  | sec17552 (facts : AccountingYear.ShortFacts × AnnualTaxLaw.ShortPersonal)
  | sec17559 (facts : LivestockSale1997)
  | sec17560 (facts : CarryLaw.ActChanges × CarryLaw.DeferredCharge)
  | sec17560_5 (facts : CarryLaw.BusinessBook)
  | sec17565 (facts : AccountingYear.ShortFacts)
  | secUS_5 (facts : RateReferral)
  | secUS_12 (facts : RateReferral)
  | secUS_15 (facts : AccountingYear.RateChange)
  | secUS_269A (facts : Expense.Services)
  | secUS_441 (facts : YearBasis441)
  | secUS_443 (facts : BriefPeriod)
  deriving Repr, ToJson, FromJson

def selectRuleForPeriod : YearAndTimingEntry → Plan Effect
  | .sec17551 x => ⟨"17551",stateAccounting x⟩
  | .sec17552 x => ⟨"17552",shortStateTax x⟩
  | .sec17559 x => ⟨"17559",stateWeatherElection x⟩
  | .sec17560 x => ⟨"17560",exceptedInstallments x⟩
  | .sec17560_5 x => ⟨"17560.5",excessTrade2025 x⟩
  | .sec17565 x => ⟨"17565",matchedYear x⟩
  | .secUS_5 x => ⟨"US:5",individualReferral x⟩
  | .secUS_12 x => ⟨"US:12",corporateReferral x⟩
  | .secUS_15 x => ⟨"US:15",adjustedHighest x⟩
  | .secUS_269A x => ⟨"US:269A",reallocateServices x⟩
  | .secUS_441 x => ⟨"US:441",annualAccountingPeriod x⟩
  | .secUS_443 x => ⟨"US:443",shortPeriod443 x⟩

def yearsAndMethodsRule := readPlan selectRuleForPeriod
theorem yearsAndMethods_cases (k : String) (x : YearAndTimingEntry) (v : Judgments Effect) :
    resolve (yearsAndMethodsRule k) x = some v ↔ permits (yearsAndMethodsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
