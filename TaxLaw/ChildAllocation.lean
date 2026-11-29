import TaxLaw.JointCustodyTest
import TaxLaw.DecreeReturn
namespace TaxLaw.ParentLaw
open Lean
open OrdinaryBase
-- §152(e). Non-residence, age, citizenship, ID and other surviving
-- requirements are determined separately. A release alone is not a
-- new qualification. CostParent includes support from a new spouse.
structure Exception152 where
  parents : TwoParents
  writing : CustodyBasis
  remainingChild : Bool
  remainingRelative : Bool
  deriving Repr, ToJson, FromJson
def documentEffect (p : TwoParents) : CustodyBasis → Prop
  | .noRelease => False
  | .current x => properDocument x.writing ∧ x.signedUnconditionalNonclaimDesignatesOtherAndYear ∧
      ¬x.revocationCovers2025AndReasonableWrittenNoticeYear.any (· < 2025) ∧ x.attachedThisYear
  | .prior x => x.decreeOrWrittenAgreement ∧ x.executionYear < 1985 ∧
      x.givesOther151OnJanuary11985AndThisYear ∧ ¬x.modifiedToDisapplyAfter1984 ∧ 600 ≤ forChild p.other
def CustodyAndSupport (p : TwoParents) : Prop :=
  p.separated ≠ .none ∧
  2*(forChild p.custodian + forChild p.other) > forChild p.custodian + forChild p.other + p.nonparentSupport ∧
  183 ≤ p.daysEitherHadLegalCustody ∧ p.daysEitherHadLegalCustody ≤ 365 ∧ p.multipleSupportInstead = false
def released (x : Exception152) :=
  noncustodial x.parents x.writing x.remainingChild x.remainingRelative
def IsReleased (x : Exception152) :=
  CustodyAndSupport x.parents ∧ documentEffect x.parents x.writing ∧
    (x.remainingChild ∨ x.remainingRelative)
theorem release_form (p : TwoParents) (a : CustodyBasis) :
    transfers152 p a = true ↔ CustodyAndSupport p ∧ documentEffect p a := by
  have h : common152e p = true ↔ CustodyAndSupport p := common_requirements _
  cases a <;> simp [transfers152,documentEffect,attached152,signed8332,oldRelease,oldInstrument,h,and_assoc]
theorem release_grounds (x : Exception152) (b : Bool) :
   some (released x) = some b ↔ (b = true ↔ IsReleased x) := by
  have e : released x = true ↔ IsReleased x := by
    simp [released,noncustodial,release_form,IsReleased,and_assoc]
  cases b <;> simp_all <;> grind
-- Medical care for a child of divorced or separated parents under
-- §213(d)(5) is independent of who signs the declaration.
theorem medical_share (x : Exception152) (b : Bool) :
   some (bothMedical213 x.parents) = some b ↔ (b = true ↔ CustodyAndSupport x.parents) := by
  have h : bothMedical213 x.parents = true ↔ CustodyAndSupport x.parents := common_requirements _
  cases b <;> simp_all <;> grind
def releaseAsk (year : Nat) : Exception152 :=
  let q := revokeYear year
  ⟨parents2025 q,(q.document.map CustodyBasis.current).getD .noRelease,true,false⟩
end TaxLaw.ParentLaw
