import TaxLaw.BodyLanguage
namespace TaxLaw.ByText
open Lean
open LiteralLaw (Reading accountsFor complete_effect)
variable {K X Y : Type}
-- Typed answers and a separate specification for each reachable question.
structure Deduction (Y : Type) where
  result : Option Y
  permits : Y → Prop
  correct : ∀ e, result = some e ↔ permits e
def pending : Deduction Y := ⟨none,fun _ => False,by simp⟩
def fromRule {α} (write : α → Y) (value : Option α) (fits : α → Prop)
    (proof : ∀ y, value = some y ↔ fits y) : Deduction Y :=
  ⟨value.map write,fun y => ∃ a, fits a ∧ write a = y,by simp [Option.map_eq_some_iff,proof]⟩
structure Group (K X Y : Type) where
  text : K → List String
  question : K → X → Deduction Y
def Group.program (g : Group K X Y) (c : K) : Reading X Y :=
  ⟨g.text c,fun x => (g.question c x).result,
   fun x => (g.question c x).permits,fun x => (g.question c x).correct⟩
structure Input (K X : Type) where
  rule : K
  context : Option Bool
  question : X
  deriving Repr,ToJson,FromJson
def Group.apply (g : Group K X Y) (i : Input K X) :=
  LiteralLaw.attach (g.program i.rule) i.context i.question
structure Group.Entry (g : Group K X Y) (p : Paragraphs.Page) where
  rule : K
  bound : accountsFor (g.program rule) p
theorem full_reading (g : Group K X Y) {p : Paragraphs.Page} (c : g.Entry p)
    (s : Option Bool) (q : X) (v : Y) :
    g.apply ⟨c.rule,s,q⟩ = .effect v ↔
      s = some true ∧ p.body.map Prod.snd = g.text c.rule ∧ (g.question c.rule q).permits v := by
  have src : p.body.map Prod.snd = g.text c.rule := c.bound.1
  simp only [Group.apply,complete_effect,Group.program,src,true_and]
end TaxLaw.ByText
