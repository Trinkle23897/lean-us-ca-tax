import TaxLaw.SeniorDay
import TaxLaw.Dependents
namespace TaxLaw.OrdinaryBase
open Lean
open Lists
inductive Parentage where
  | byBirth | step | adopted | placedForAdoption
  | foster (authorizedAgency competentCourt : Bool)
  deriving DecidableEq, Repr, ToJson, FromJson
def byBloodOrStep : Parentage → Bool
  | .foster _ _ => false
  | _ => true
def fosterChild : Parentage → Bool
  | .foster a c => a || c
  | _ => false
def parentChild (p : Parentage) := byBloodOrStep p || fosterChild p

theorem child_placement (p : Parentage) :
    Lists.read (.logic .anyOf) [88,89] (evidenceFor [(88,byBloodOrStep p),(89,fosterChild p)]) =
      .resolved (.test (.condition (parentChild p))) := by evaluate_group; rfl

inductive Blood where | full | half | step
  deriving DecidableEq, Repr, ToJson, FromJson
-- A sibling line counts generations below that sibling.
-- "parentSibling" denotes a full or half sibling. In-laws
-- are the six classes in (d)(2)(G), not a spouse's ancestors.
inductive Link where
  | childLine (p : Parentage) (below : Nat)
  | siblingLine (b : Blood) (below : Nat)
  | parent | furtherAncestor | stepParent | parentSibling
  | childsSpouse | spouseParent | siblingInLaw | unrelated
  deriving DecidableEq, Repr, ToJson, FromJson

def childLineOK : Link → Bool
  | .childLine p _ => parentChild p
  | _ => false
def siblingOK : Link → Bool
  | .siblingLine .. => true
  | _ => false
def directChild : Link → Bool
  | .childLine p 0 => parentChild p
  | _ => false
def adopted152 (x : Link) :=
  x == .childLine .adopted 0 || x == .childLine .placedForAdoption 0
def linkQC (x : Link) := childLineOK x || siblingOK x
def bloodQR : Link → Nat
  | .childLine p _ => if parentChild p then 38 else 0
  | .siblingLine _ 0 => 39
  | .parent | .furtherAncestor => 40
  | .stepParent => 41
  | .siblingLine b 1 => if b == .step then 0 else 42
  | .parentSibling => 43
  | .childsSpouse | .spouseParent | .siblingInLaw => 44
  | _ => 0

structure SharedHome where
  commonAbodeAndMemberAllYear : Bool
  spouseDuringYearIgnoring7703 : Bool
  violatesLocalLaw : Bool
  deriving Repr,ToJson,FromJson
def lawfulMember (s : SharedHome) := s.commonAbodeAndMemberAllYear && !s.violatesLocalLaw
def householdOnly (s : SharedHome) := lawfulMember s && !s.spouseDuringYearIgnoring7703
def linkQR (x : Link) (s : SharedHome) :=
  (38 ≤ bloodQR x && bloodQR x ≤ 44) || householdOnly s

theorem child_line (x : Link) :
    Lists.read (.logic .anyOf) [18,19] (evidenceFor [(18,childLineOK x),(19,siblingOK x)]) =
      .resolved (.test (.condition (linkQC x))) := by evaluate_group; rfl

theorem kinship_limits (s : SharedHome) :
    linkQC (.siblingLine .step 1) ∧ linkQR (.siblingLine .step 1) s = householdOnly s ∧
    linkQR (.siblingLine .half 1) s ∧ linkQR (.siblingLine .half 2) s = householdOnly s ∧
    (s.violatesLocalLaw || s.spouseDuringYearIgnoring7703 → !linkQR .unrelated s) := by
  simp [linkQC,linkQR,bloodQR,siblingOK,householdOnly,lawfulMember]; grind

theorem relative_line (x : Link) (s : SharedHome) :
    Lists.read (.logic .anyOf) (codes 38 7 ++ [45]) (matchedFacts (codes 38 7 ++ [45])
      (fun i => if i = 45 then householdOnly s else i == bloodQR x)) =
      .resolved (.test (.condition (linkQR x s))) := by
  rw [all_tests _ _ _ (by decide)]
  have p : (codes 38 7).any (fun i => if i = 45 then householdOnly s else i == bloodQR x) =
      (38 ≤ bloodQR x && bloodQR x ≤ 44) := by
    apply Bool.eq_iff_iff.mpr
    simp [codes,List.mem_range']
    constructor
    · rintro ⟨i,hi,v⟩; split at v <;> simp_all <;> omega
    · intro h
      refine ⟨bloodQR x, ⟨bloodQR x-38, by omega, by omega⟩,?_⟩
      simp [show bloodQR x ≠ 45 by omega]
  simp [List.any_append, supports,linkQR,p]
end TaxLaw.OrdinaryBase
