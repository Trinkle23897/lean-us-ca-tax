import TaxLaw.PurposeScope
namespace TaxLaw.Subclauses
open Lean
structure Place where
  key : String
  sha256 : String
  position : Nat
  path : Labels
  deriving ToJson,FromJson,Repr,DecidableEq

def Place.anchor (p : Place) : Evidence.Anchor := ⟨p.key,p.sha256⟩
def same (a b : Place) := a.key == b.key && a.sha256 == b.sha256
theorem same_iff (a b : Place) : same a b ↔ a.anchor = b.anchor := by
  simp [same,Place.anchor]

-- Level names presuppose standard numbered units. Nonstandard
-- numbering and multiple versions are resolved at the source check.
inductive Extent where | unresolved | inside | notSupportedHere
  deriving ToJson,Repr,DecidableEq
def reaches (d : Purpose) (source atUse : Place) : Extent :=
  match d.region source.path with
  | none => .unresolved
  | some path =>
    if source.key == atUse.key && source.sha256 != atUse.sha256 then .unresolved
    else if same source atUse && atUse.path.take path.length == path then .inside
    else .notSupportedHere

def Supports (d : Purpose) (source atUse : Place) : Prop :=
   source.anchor = atUse.anchor ∧
   ∃ path, d.region source.path = some path ∧ path <+: atUse.path
theorem within_purpose (d : Purpose) (source atUse : Place) :
    reaches d source atUse = .inside ↔ Supports d source atUse := by
  unfold reaches Supports
  cases h : d.region source.path
  · simp
  · simp only [Option.some.injEq,exists_eq_left',List.prefix_iff_eq_take]
    simp [Place.anchor,same];grind

theorem remains_inside (d : Purpose) (a b : Place) (more : Labels)
    (yes : reaches d a b = .inside) :
    reaches d a {b with path := b.path ++ more} = .inside := by
  obtain ⟨eq,p,h,ab⟩ := (within_purpose ..).mp yes
  exact (within_purpose ..).mpr ⟨eq,p,h,ab.trans (List.prefix_append ..)⟩

theorem other_branch (d : Purpose) (a b : Place)
    (region : d.region a.path = some (before++[letter]))
    (different : b.path[before.length]? ≠ some letter) :
    reaches d a b ≠ .inside := by
  intro yes
  obtain ⟨_,p,u,rest,v⟩ := (within_purpose ..).mp yes
  have : p = before++[letter] := Option.some.inj (u.symm.trans region)
  subst p
  exact different (by rw [←v,List.append_assoc];simp)
end TaxLaw.Subclauses
