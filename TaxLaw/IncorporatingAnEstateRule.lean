import TaxLaw.ExchangeOfAPooledFund
namespace TaxLaw.FiduciaryLaw
open Lean
/-- The validity and structural location of a citation in
    the governing federal edition are independent of its number.
    Other displacement includes dates and RTC modifications. -/
structure IncorporationJ where
  point : FederalPoint
  validInGoverningEdition : Bool
  locatedInSubchapterJ : Bool
  otherStateRuleDisplaces : Option Bool
  deriving Repr, ToJson, FromJson

def excludedJ (q : FederalPoint) :=
   excludesJ .personal q || excludesJ .settlement q || excludesJ .offshore q || excludesJ .minimum q

def inPart (estate : Bool) (x : IncorporationJ) :=
   x.point.part10 && x.validInGoverningEdition &&
     (if estate then x.locatedInSubchapterJ else x.point.number == 584)

/-- A request above the scope of a specific exclusion asks
    about a partly displaced rule. Require a narrower target. -/
def mixedJ (q : FederalPoint) :=
   (q.number == 642 && q.path.isEmpty) ||
   (q.number == 692 && (q.path.isEmpty || q.path == ["d"]))

def importsJ (estate : Bool) (x : IncorporationJ) :=
   if !inPart estate x || (estate && excludedJ x.point) then some false
   else if estate && mixedJ x.point then none
   else x.otherStateRuleDisplaces.map (!·)

def Reachable (estate : Bool) (x : IncorporationJ) :=
    inPart estate x ∧ (estate → ∀ r, ¬Removes r x.point)

theorem coverage_of_import (b : Bool) (q : IncorporationJ) (v : Bool) :
   importsJ b q=some v ↔
    (¬v ∧ ¬Reachable b q) ∨
    (Reachable b q ∧ ¬(b ∧ mixedJ q.point) ∧ q.otherStateRuleDisplaces=some (!v)) := by
  have off (r) := (all_descendants r q.point _).mp rfl
  have h : ¬excludedJ q.point ↔ ∀ r, ¬Removes r q.point := by
    simp only [excludedJ,Bool.or_eq_true,off,not_or]
    exact ⟨fun a r => by cases r <;> grind,fun a => ⟨⟨⟨a _,a _⟩,a _⟩,a _⟩⟩
  simp only [Reachable,←h,importsJ]
  cases q.otherStateRuleDisplaces <;> cases v <;> simp <;> grind

def adopted (num : Nat) : IncorporationJ := ⟨⟨true,num,[]⟩,true,num==644,some false⟩

theorem unknown_other_overrides :
  importsJ true {adopted 644 with otherStateRuleDisplaces := none}=none ∧
  importsJ true ⟨⟨true,692,["d"]⟩,true,true,some false⟩=none ∧
  importsJ true ⟨subparagraphJ,true,true,none⟩=some false := by decide +kernel
end TaxLaw.FiduciaryLaw
