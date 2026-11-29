import TaxLaw.ScopeUse
namespace TaxLaw.LiteralLaw
open Lean
-- A local, exhaustively transcribed reading. No arbitrary "other
-- terms" field in a constructor will stand for remaining text.
-- Applicable year and overrides elsewhere remain independent facts.
open SourceReading
variable {α β : Type}
structure Reading (α β : Type) where
  words : List String
  run : α → Option β
  Entails : α → β → Prop
  faithful : ∀ x y, run x = some y ↔ Entails x y

def attach (r : Reading α β) (inScope : Option Bool) (x : α) : Decision β :=
  match inScope with
  | none => .review
  | some false => .outside
  | some true => match r.run x with | some v => .effect v | none => .review

theorem complete_effect (r : Reading α β) (s : Option Bool) (x : α) (y : β) :
    attach r s x = .effect y ↔ s = some true ∧ r.Entails x y := by
  rw [←r.faithful]
  cases s with
  | none => simp [attach]
  | some b => cases b <;> cases g : r.run x <;> simp [attach,g]
theorem unique_effect (r : Reading α β) (x : α) (y z : β)
    (one : r.Entails x y) (two : r.Entails x z) : y = z := by
  have first := (r.faithful ..).mpr one
  have second := (r.faithful ..).mpr two
  grind
theorem unresolved (r : Reading α β) (x : α) (s : Option Bool) :
    attach r s x = .review ↔ s = none ∨ (s = some true ∧ ¬∃ y, r.Entails x y) := by
  simp only [←r.faithful]
  cases s with
  | none => simp [attach]
  | some b => cases b <;> cases g : r.run x <;> simp [attach,g]

def accountsFor (r : Reading α β) (p : Paragraphs.Page) :=
  p.body.map Prod.snd = r.words ∧ r.words ≠ []
theorem nothing_left {r : Reading α β} (p : Paragraphs.Page) (bound : accountsFor r p) :
    p.body.length = r.words.length ∧
    (∀ (i : Nat) locator text, p.body[i]? = some (locator,text) → r.words[i]? = some text) ∧
    (∀ (i : Nat) text, r.words[i]? = some text → ∃ locator, p.body[i]? = some (locator,text)) := by
  rw [←bound.1];simp only [List.length_map,List.getElem?_map,true_and]
  refine ⟨by intros; simp_all,?_⟩
  intro i text ok
  cases g : p.body[i]? with
  | none => simp [g] at ok
  | some q => cases q; simp_all

-- Claim provisions name an agency. A statutory successor must be
-- resolved before comparing the defendant or recipient with it.
inductive Agency where | board | department | franchise | treasurer | controller
  deriving DecidableEq,Repr,ToJson,FromJson
def Agency.text : Agency → String
  | .board => "board" | .department => "department" | .franchise => "Franchise Tax Board"
  | .treasurer => "State Treasurer" | .controller => "Controller"
end TaxLaw.LiteralLaw
