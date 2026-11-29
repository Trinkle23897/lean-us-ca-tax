import TaxLaw.Incorporation
import TaxLaw.ReadingGroup
namespace TaxLaw.ExpenseLaw
open Lean
open Incorporation (Regime Effect)

deriving instance FromJson for Regime

inductive UseOfReference where | include | subjectToOtherLaw | exclude
  deriving DecidableEq, Repr

/-- The regime comes from the RTC Part in which the entire
    sentence appears. Use the same federal address in the rendering
    and in the decision. No meaning is inferred from a heading. -/
structure Direction where
  regime : Regime
  number : String
  path : List String
  heading : String
  op : UseOfReference
  deriving DecidableEq

def Direction.text (r : Direction) :=
  let suffix := match r.op with
    | .include => " shall apply."
    | .subjectToOtherLaw => " shall apply, except as otherwise provided."
    | .exclude => " shall not apply."
  let explanation := if r.heading.isEmpty then "" else ", relating to " ++ r.heading ++ ","
  (Incorporation.Reference.specific r.number r.path none).print ++
    " of the Internal Revenue Code" ++ explanation ++ suffix

/-- One existing federal provision in a named edition. The RTC
    sentence must be operative. Priority also covers interaction
    with state exceptions not printed in the sentence itself. -/
structure AtPoint where
   regime : Regime
   number : String
   path : List String
   higherRuleApplies : Option Bool
   applicableIRCDate : Option Nat
   deriving Repr, ToJson, FromJson

def Direction.covers (d : Direction) (p : AtPoint) :=
   p.regime==d.regime && p.number==d.number && d.path.isPrefixOf p.path

def Within (d : Direction) (p : AtPoint) :=
    p.regime=d.regime ∧ p.number=d.number ∧ ∃ rest, p.path=d.path++rest

theorem entire_target (d : Direction) (p : AtPoint) :
    d.covers p ↔ Within d p := by
  simp [Direction.covers,Within,List.IsPrefix];grind

/-- A reference by a direct RTC instruction in 2025 with the
    ordinary specified date. Supply any different priority or
    vintage separately. This verdict concerns that reference only. -/
def resolvePoint (d : Direction) (p : AtPoint) : Effect :=
  if !d.covers p then .outside
  else match p.higherRuleApplies with
    | none => .reviewPriority
    | some true => .yields
    | some false =>
      if d.op = .exclude then .excludedHere
      else if p.applicableIRCDate = Incorporation.specified 2025 false
        then .refer 20250101 else .reviewEdition

def ClearPoint (d : Direction) (x : AtPoint) := Within d x ∧ x.higherRuleApplies=some false

def DirectiveEffect (d : Direction) (p : AtPoint) : Effect → Prop
 | .outside => ¬Within d p
 | .reviewPriority => Within d p ∧ p.higherRuleApplies=none
 | .yields => Within d p ∧ p.higherRuleApplies=some true
 | .excludedHere => ClearPoint d p ∧ d.op=.exclude
 | .reviewEdition => ClearPoint d p ∧ d.op≠.exclude ∧ p.applicableIRCDate≠some 20250101
 | .refer day => ClearPoint d p ∧ d.op≠.exclude ∧ day=20250101 ∧ p.applicableIRCDate=some day

theorem all_reference_branches (d : Direction) (p : AtPoint) (v : Effect) :
   some (resolvePoint d p)=some v ↔ DirectiveEffect d p v := by
  have cal : Incorporation.specified 2025 false=some 20250101 := rfl
  simp only [resolvePoint,Option.some.injEq,cal,DirectiveEffect,ClearPoint,←entire_target]
  cases v <;> cases h : p.higherRuleApplies <;> simp <;> grind

theorem no_substitute (d : Direction) (p : AtPoint) (v : Effect)
    (excluded : d.op=.exclude) (verdict : DirectiveEffect d p v) :
    ∀ n, v≠.refer n := by
  intro n eq
  subst v
  simp [DirectiveEffect,excluded] at verdict
end TaxLaw.ExpenseLaw
