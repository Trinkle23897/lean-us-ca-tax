import TaxLaw.CaliforniaABLEPayments

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EducationPlanStatus where
  | tax17140 (x : GoldenStateSchool)
  | tax24306 (x : GoldenStateSchool)
  | tax17140z3 (x : CaliforniaTuitionPlan)
  | tax23711 (x : CaliforniaTuitionPlan)
  | tax17140z4 (x : CalAbleReport)
  | tax23711z4 (x : CalAbleReport)
  deriving Repr, FromJson, ToJson

def schoolPlanStatesPlan : EducationPlanStatus → Plan Effect
  | .tax17140 x => ⟨"17140",scholarBenefitsRows false x⟩
  | .tax24306 x => ⟨"24306",scholarBenefitsRows true x⟩
  | .tax17140z3 x => ⟨"17140.3",generalTuitionPlan false x⟩
  | .tax23711 x => ⟨"23711",generalTuitionPlan true x⟩
  | .tax17140z4 x => ⟨"17140.4",statutoryABLE false x⟩
  | .tax23711z4 x => ⟨"23711.4",statutoryABLE true x⟩

abbrev schoolPlanStatesRule := readPlan schoolPlanStatesPlan
theorem schoolPlanStates_cases (k : String) (q : EducationPlanStatus) (v : Judgments Effect) :
    resolve (schoolPlanStatesRule k) q = some v ↔ permits (schoolPlanStatesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
