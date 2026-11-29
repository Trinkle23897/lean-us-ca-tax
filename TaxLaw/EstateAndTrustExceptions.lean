import TaxLaw.ForeignTransferGains
namespace TaxLaw.FiduciaryLaw
open Lean
/-- Each target is a complete section or a named paragraph of
    Subchapter J. Part 10 is the scope of these RTC exclusions.
    The path starts immediately below the federal section. -/
structure FederalPoint where
  part10 : Bool
  number : Nat
  path : List String
  deriving Repr, ToJson, FromJson

inductive Omission where | personal | settlement | offshore | minimum
  deriving DecidableEq

def Omission.reference : Omission → Nat × List String
  | .personal => (642,["b"])
  | .settlement => (646,[])
  | .offshore => (684,[])
  | .minimum => (692,["d","2"])

def Removes (c : Omission) (s : FederalPoint) :=
  s.part10 ∧ s.number=c.reference.1 ∧ ∃ rest, s.path=c.reference.2 ++ rest

def excludesJ (c : Omission) (s : FederalPoint) :=
  s.part10 && s.number == c.reference.1 && c.reference.2.isPrefixOf s.path

theorem all_descendants (c : Omission) (s : FederalPoint) (v : Bool) :
    some (excludesJ c s)=some v ↔ (v ↔ Removes c s) := by
  have h : excludesJ c s ↔ Removes c s := by
    simp [excludesJ,Removes,List.IsPrefix];grind
  cases v <;> simp [←h]

def subparagraphJ : FederalPoint := ⟨true,642,["b","2","C"]⟩

theorem credit_and_charity_distinct :
    excludesJ .personal subparagraphJ = true ∧
    excludesJ .personal ⟨true,642,["c","2"]⟩ = false ∧
    excludesJ .minimum ⟨true,692,["d","1"]⟩ = false := by decide +kernel
end TaxLaw.FiduciaryLaw
