import TaxLaw.CorporateShareChanges

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive InterestInBusinessStockFacts where
  | secUS_1042 (facts : EmployeePortfolio)
  | secUS_1059 (facts : CorporateDistribution)
  deriving Repr, ToJson, FromJson

def dividendsAndEmployeesPlan : InterestInBusinessStockFacts → Plan Effect
  | .secUS_1042 x => ⟨"US:1042",EmployeePortfolio.lines x⟩
  | .secUS_1059 x => ⟨"US:1059",CorporateDistribution.lines x⟩

def dividendsAndEmployeesRule := readPlan dividendsAndEmployeesPlan
theorem dividendsAndEmployees_cases (k : String) (x : InterestInBusinessStockFacts) (v : Judgments Effect) :
    resolve (dividendsAndEmployeesRule k) x = some v ↔ permits (dividendsAndEmployeesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
