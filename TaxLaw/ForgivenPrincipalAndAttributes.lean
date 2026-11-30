import TaxLaw.DebtorAndCreditorEnrollment

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ForgivenPrincipalAndAttributesFacts where
  | secUS_108 (facts : DischargeLedgers)
  deriving Repr, ToJson, FromJson

def dischargeLedgersPlan : ForgivenPrincipalAndAttributesFacts → Plan Effect
  | .secUS_108 x => ⟨"US:108",cancellationRows108 x⟩

def dischargeLedgersRule := readPlan dischargeLedgersPlan
theorem dischargeLedgers_cases (k : String) (x : ForgivenPrincipalAndAttributesFacts) (v : Judgments Effect) :
    resolve (dischargeLedgersRule k) x = some v ↔ permits (dischargeLedgersRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
