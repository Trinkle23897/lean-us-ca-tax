import TaxLaw.FamilyAndReleaseTests

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive GrossAndTaxableIncome where
  | secUS_61 (facts : List Definitions.Receipt61)
  | secUS_62 (facts : EmployeeYear)
  | secUS_63 (facts : DeductionYear)
  | secUS_67 (facts : ItemizedTests67)
  | secUS_151 (facts : DeductionYear)
  | secUS_152 (facts : DependencyStudy)
  | secUS_153 (facts : DeductionYear)
  deriving Repr, ToJson, FromJson

def federalDeductionPlan : GrossAndTaxableIncome → Plan Effect
  | .secUS_61 x => ⟨"US:61",gross61Rows x⟩
  | .secUS_62 x => ⟨"US:62",computeAGIRows x⟩
  | .secUS_63 x => ⟨"US:63",taxableRows63 x⟩
  | .secUS_67 x => ⟨"US:67",businessDeductions67 x⟩
  | .secUS_151 x => ⟨"US:151",exemptionRows151 x⟩
  | .secUS_152 x => ⟨"US:152",dependencyRows x⟩
  | .secUS_153 x => ⟨"US:153",crossReferences153 x⟩

def filingBaseRule := readPlan federalDeductionPlan
theorem filingBase_cases (k : String) (x : GrossAndTaxableIncome) (v : Judgments Effect) :
    resolve (filingBaseRule k) x = some v ↔ permits (filingBaseRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
