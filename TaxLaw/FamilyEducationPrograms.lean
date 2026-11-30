import TaxLaw.CoverdellAndTuition

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FamilyEducationProgramsFacts where
  | secUS_529 (facts : TuitionYear)
  | secUS_529A (facts : DisabilityYear)
  | secUS_530 (facts : FamilyEducation)
  deriving Repr, ToJson, FromJson

def dependentProgramsPlan : FamilyEducationProgramsFacts → Plan Effect
  | .secUS_529 x => ⟨"US:529",TuitionYear.lines x⟩
  | .secUS_529A x => ⟨"US:529A",DisabilityYear.lines x⟩
  | .secUS_530 x => ⟨"US:530",FamilyEducation.lines x⟩

def dependentProgramsRule := readPlan dependentProgramsPlan
theorem dependentPrograms_cases (k : String) (x : FamilyEducationProgramsFacts) (v : Judgments Effect) :
    resolve (dependentProgramsRule k) x = some v ↔ permits (dependentProgramsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
