import TaxLaw.ParagraphJudgments
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
variable {K Q R X Y : Type} (g : ByText.Group K Q R)

/-- A total interpretation over the stated fact domain. Its output is the
    ordinary API reply. Each printed paragraph has one or more independent
    conclusions. The adequacy of their legal interpretation is a separate issue. -/
structure Interpretation (k : K) where
  Facts : Type
  inhabited : Nonempty Facts
  Effect : Type
  ask : Facts → Q
  reply : Judgments Effect → R
  terms : Facts → Plan Effect
  covered : ∀ x, coveredRows (terms x) (g.text k)
  runs : ∀ x, g.apply ⟨k,some true,ask x⟩ = .effect (reply (decidePlan (terms x)))

-- A family shares a fact type. Restrict it only by the statutory question,
-- never by filtering for successful answers.
def interpretationOf (target : X → K) (make : X → Plan Y) (question : X → Q)
    (reply : Judgments Y → R) (proof : ∀ x, coveredRows (make x) (g.text (target x)) ∧
     g.apply ⟨target x,some true,question x⟩= .effect (reply (decidePlan (make x))))
    (sample : X) : Interpretation g (target sample) where
  Facts := {x : X // target x = target sample}
  inhabited := ⟨⟨sample,rfl⟩⟩
  Effect := Y
  ask := fun x => question x.val
  reply := reply
  terms := fun x => make x.val
  covered x := by
    have h := (proof x.val).1
    rw [x.property] at h
    exact h
  runs x := by
    have h := (proof x.val).2
    rw [x.property] at h
    exact h

def CoversSource (p : Paragraphs.Page) (rule : K) (contract : Interpretation g rule) : Prop :=
    p.body.map Prod.snd = g.text rule ∧
    ∀ x : contract.Facts, ∃ v : Judgments contract.Effect,
       g.apply ⟨rule,some true,contract.ask x⟩=.effect (contract.reply v) ∧
       (∀ i, (∃ t,claimAt v i 0=some t) ↔ i<p.body.length) ∧
       (∀ i j, claimAt v i j=(claimAt (contract.terms x).rows i j).map judge) ∧
       ∀ i j result, claimAt v i j=some (.enacted result) ↔
         ∃ s,claimAt (contract.terms x).rows i j=some s ∧
               s.condition ∧ ¬s.exception ∧ s.effect=result

theorem every_answer_on_record (p : Paragraphs.Page) (rule : K)
    (verified : Interpretation g rule) (t : p.body.map Prod.snd = g.text rule) :
    CoversSource g p rule verified := by
  refine ⟨t,fun x => ⟨decidePlan (verified.terms x),verified.runs x,?_,
    decision_at (verified.terms x),every_effect_iff (verified.terms x)⟩⟩
  intro i
  have a := every_paragraph_answered (verified.terms x) (g.text rule) (verified.covered x) i
  simpa only [←t,List.length_map] using a
end TaxLaw.CodeConstructionLaw
