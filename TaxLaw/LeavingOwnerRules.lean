import TaxLaw.MarkedAndWithheldPayments

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LeavingTaxQuestions where
  | former877 (x : FormerCitizenGain)
  | mark877A (x : ExitEvents)
  deriving Repr, FromJson, ToJson

def departingOwnersPlan : LeavingTaxQuestions → Plan Effect
  | .former877 x => ⟨"US:877",formerSourceRows x⟩
  | .mark877A x => ⟨"US:877A",terminationEffects x⟩

abbrev departingOwnersRule := readPlan departingOwnersPlan
theorem departingOwners_cases (k : String) (q : LeavingTaxQuestions) (v : Judgments Effect) :
    resolve (departingOwnersRule k) q = some v ↔ permits (departingOwnersRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
