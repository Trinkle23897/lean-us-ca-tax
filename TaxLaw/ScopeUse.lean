import TaxLaw.PurposeIndex
namespace TaxLaw.Subclauses
open Lean
structure ScopeUse extends Review where
  nearestAtEachStep : Bool
  deriving Repr, ToJson

def scopeUse (input : IndexedUse) : ScopeUse :=
  ⟨inspect input,ordered input.catalogue input.question.use⟩
theorem ordered_and_inside (input : IndexedUse) :
    (scopeUse input).allStepsConfirmed ↔
    (scopeUse input).nearestAtEachStep ∧ input.question.use.accept := by
  cases h : ordered input.catalogue input.question.use <;> simp [scopeUse,inspect,h,assess]
theorem calculate_at_source {p : Paragraphs.Page} (entries : List (Entry p))
    (q : Invocation) (points : UsePoints q.use p) :
    (scopeUse ⟨index entries,q⟩).allStepsConfirmed ↔
       ordered (index entries) q.use ∧ q.use.printed p ∧
          q.use.applications ≠ [] ∧ Allowed q.use.last q.use.first q.use.applications :=
  confirmed entries q points
end TaxLaw.Subclauses
