import TaxLaw.ProceedsOfPrincipalHome

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TrainingAndResidence where
  | sec17149 (facts : BusBenefit)
  | sec17151 (facts : SchoolAidYear)
  | secUS_127 (facts : SchoolAidYear)
  | secUS_117 (facts : AcademicBenefits)
  | secUS_84 (facts : Listed.Donation)
  | secUS_121 (facts : DwellingGain)
  | sec17152 (facts : DwellingGain)
  deriving Repr, ToJson, FromJson

def benefitsAtHome : TrainingAndResidence → Plan Effect
  | .sec17149 x => ⟨"17149",commuteRows x⟩
  | .sec17151 x => ⟨"17151",degreeReimbursement true x⟩
  | .secUS_127 x => ⟨"US:127",degreeReimbursement false x⟩
  | .secUS_117 x => ⟨"US:117",scholarshipRows x⟩
  | .secUS_84 x => ⟨"US:84",partyTransfer x⟩
  | .secUS_121 x => ⟨"US:121",principalHomeLaw x⟩
  | .sec17152 x => ⟨"17152",stateHomeLines x⟩

def educationAndDwellingRule := readPlan benefitsAtHome
theorem educationAndDwelling_cases (k : String) (x : TrainingAndResidence) (v : Judgments Effect) :
    resolve (educationAndDwellingRule k) x = some v ↔ permits (educationAndDwellingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
