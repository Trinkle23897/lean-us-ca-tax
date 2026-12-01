import TaxLaw.ReviewEvidence
import TaxLaw.LegalEffectOfReferences

namespace TaxLaw.ReviewEvidence
open CodeConstructionLaw ConstructionLaw

/-- For the express "see" references in IRC §7806(a).
    The referenced provision may independently create a liability. -/
def pointers (targets : List String) : List (Norm Effect) :=
  targets.map fun k => clause True False (.reference k)

def see (targets : List String) : Rule :=
  rule (fun (_ : Unit) => pointers targets) ()

theorem points_only (targets : List String) :
    independent .seeWithinTitle = some false ∧
    independent .seeOtherLaw = some false ∧
    independent .lawBeingReferenced = none ∧
    ((pointers targets).map judge = targets.map (fun k => .enacted (.reference k))) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [pointers, List.map_map, Function.comp_def, judge, clause]
end TaxLaw.ReviewEvidence
