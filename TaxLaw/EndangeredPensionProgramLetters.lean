import TaxLaw.RescueOfMultiemployerPlans

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EndangeredPensionProgramQuery where
  | code432 (x : UnionRecovery)
  deriving Repr, FromJson, ToJson

def progressInBargainedRecoveryPlan : EndangeredPensionProgramQuery → Plan Effect
  | .code432 x => ⟨"US:432",allUnionRecovery x⟩

abbrev progressInBargainedRecoveryRule := readPlan progressInBargainedRecoveryPlan
theorem progressInBargainedRecovery_cases (k : String) (q : EndangeredPensionProgramQuery) (v : Judgments Effect) :
    resolve (progressInBargainedRecoveryRule k) q = some v ↔ permits (progressInBargainedRecoveryRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
