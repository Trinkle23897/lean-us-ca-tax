import TaxLaw.JointNotices
namespace TaxLaw.JointCondition
open Lean
-- Short equations preserve direction when the individual operands
-- are supplied by an economic model. The general case (missing or
-- conflicting evidence) still uses the full matrix of possibilities.
open Conditional (Link)
theorem relationships (x : Bool) :
    (implied .sufficient x = .trueOnly ↔ x) ∧
    (implied .necessary x = .falseOnly ↔ !x) ∧
    (implied .necessary x ≠ .trueOnly) ∧
    (implied .equivalent x = .trueOnly ↔ x) ∧
    (implied .equivalent x = .falseOnly ↔ !x) ∧
    (implied .unlessCondition x = .trueOnly ↔ !x) ∧
    (implied .unlessCondition x ≠ .falseOnly) := by cases x <;> decide

macro "apply_list" p:ident : tactic =>
  `(tactic| (rw [printed_inference $p _ (by decide) (by decide) rfl]
             unfold $p
             simp [explicit_groups,Form.link,relationships]))

def serviceLicense (a b result : Option Bool) : Query :=
  ⟨serviceCenter, ⟨some true,[(17,a),(18,b)],result⟩⟩
def disabledLife (provesSale : Option Bool) : Query :=
  ⟨vetContinuing,⟨some true,[(6,provesSale),(7,some false),(11,some false),(12,some false),(13,some false)],none⟩⟩

-- Negation in the consequence remains intact. The local conclusion
-- is *denial of credit*. §21(e)(9), last sentence, may preempt it.
structure Identity where
  fullNameAndAddress : Bool
  correctNumber : Bool
  recognized501c3AndExempt501a : Bool
  reasonableDueDiligenceEstablished : Bool
  deriving Repr, FromJson, ToJson

def infoAllowed (w : Identity) :=
  w.reasonableDueDiligenceEstablished ||
    (w.fullNameAndAddress && (w.correctNumber || w.recognized501c3AndExempt501a))

theorem disclosure_exception (w : Identity) :
    infoAllowed w = false ↔ !w.reasonableDueDiligenceEstablished ∧
      preview careInformation
        [(54,w.fullNameAndAddress && w.correctNumber),
         (55,w.fullNameAndAddress && w.recognized501c3AndExempt501a)] = some .trueOnly := by
  apply_list careInformation
  simp [infoAllowed]; grind
end TaxLaw.JointCondition
