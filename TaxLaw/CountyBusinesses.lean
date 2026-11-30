import TaxLaw.GroceriesByEdition

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CountyBusinessesFacts where
  | secCA_7284_RTC7284_19904666 (facts : LicenseTerms)
  | secCA_7284_1_RTC7284_1_19966922 (facts : LicenseTerms)
  | secCA_7284_3_RTC7284_3_20122133 (facts : CustomerPower)
  | secCA_7284_5_RTC7284_5_20192381 (facts : CustomerPower)
  | secCA_7284_6_RTC7284_6_2021615413 (facts : UtilityInformation)
  | secCA_7284_7_RTC7284_7_2021615414 (facts : UtilityInformation)
  | secCA_7284_9_RTC7284_9_2018611 (facts : GroceryMeasure)
  | secCA_7284_12_RTC7284_12_2018611 (facts : GroceryMeasure)
  | secCA_7284_15_RTC7284_15_2018611 (facts : GroceryMeasure)
  | secCA_7284_10_RTC7284_10_2021615415 (facts : GroceryMeasure)
  | secCA_7284_10_RTC7284_10_2021615416 (facts : GroceryMeasure)
  deriving Repr, ToJson, FromJson

def commercialLicensesPlan : CountyBusinessesFacts → Plan Effect
  | .secCA_7284_RTC7284_19904666 x => ⟨"CA:7284@RTC7284.19904666",LicenseTerms.rows x⟩
  | .secCA_7284_1_RTC7284_1_19966922 x => ⟨"CA:7284.1@RTC7284.1.19966922",LicenseTerms.exemptions x⟩
  | .secCA_7284_3_RTC7284_3_20122133 x => ⟨"CA:7284.3@RTC7284.3.20122133",CustomerPower.buses x⟩
  | .secCA_7284_5_RTC7284_5_20192381 x => ⟨"CA:7284.5@RTC7284.5.20192381",CustomerPower.generation x⟩
  | .secCA_7284_6_RTC7284_6_2021615413 x => ⟨"CA:7284.6@RTC7284.6.2021615413",UtilityInformation.returns x⟩
  | .secCA_7284_7_RTC7284_7_2021615414 x => ⟨"CA:7284.7@RTC7284.7.2021615414",UtilityInformation.audits x⟩
  | .secCA_7284_9_RTC7284_9_2018611 x => ⟨"CA:7284.9@RTC7284.9.2018611",GroceryMeasure.purpose x⟩
  | .secCA_7284_12_RTC7284_12_2018611 x => ⟨"CA:7284.12@RTC7284.12.2018611",GroceryMeasure.conflict x⟩
  | .secCA_7284_15_RTC7284_15_2018611 x => ⟨"CA:7284.15@RTC7284.15.2018611",GroceryMeasure.suit x⟩
  | .secCA_7284_10_RTC7284_10_2021615415 x => ⟨"CA:7284.10@RTC7284.10.2021615415",GroceryMeasure.classify x false⟩
  | .secCA_7284_10_RTC7284_10_2021615416 x => ⟨"CA:7284.10@RTC7284.10.2021615416",GroceryMeasure.classify x true⟩

def commercialLicensesRule := readPlan commercialLicensesPlan
theorem commercialLicenses_cases (k : String) (x : CountyBusinessesFacts) (v : Judgments Effect) :
    resolve (commercialLicensesRule k) x = some v ↔ permits (commercialLicensesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
