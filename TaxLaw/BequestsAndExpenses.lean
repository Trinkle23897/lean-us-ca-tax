import TaxLaw.TransfersToCharitableUses

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive BequestsAndExpensesFacts where
  | secUS_2053 (facts : LiabilityAtDeath)
  | secUS_2055 (facts : DedicationTerms)
  | secUS_2058 (facts : StateTaxesAtDeath)
  | secUS_2522 (facts : DedicationTerms)
  deriving Repr, ToJson, FromJson

def testamentaryChargesPlan : BequestsAndExpensesFacts → Plan Effect
  | .secUS_2053 x => ⟨"US:2053",LiabilityAtDeath.lines x⟩
  | .secUS_2055 x => ⟨"US:2055",DedicationTerms.bequestLines x⟩
  | .secUS_2058 x => ⟨"US:2058",StateTaxesAtDeath.lines x⟩
  | .secUS_2522 x => ⟨"US:2522",DedicationTerms.contributionLines x⟩

def testamentaryChargesRule := readPlan testamentaryChargesPlan
theorem testamentaryCharges_cases (k : String) (x : BequestsAndExpensesFacts) (v : Judgments Effect) :
    resolve (testamentaryChargesRule k) x = some v ↔ permits (testamentaryChargesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
