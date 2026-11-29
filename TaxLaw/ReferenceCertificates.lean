import TaxLaw.EntireReferenceSentence
namespace TaxLaw.ExpenseLaw
open Lean
open Whole (Specification Draft Certificate Approval)
open Evidence (Anchor)

/-- Whole *direct-reference* semantics. Other law determines
    annual operation, superior rules and the controlling IRC
    edition. Unknowns stay visible in the outcome. -/
def localReference (d : Direction) : Specification where
 Case := Option Bool × AtPoint
 Effect := Disposition
 applies := fun x => x.1=some true ∧ Within d x.2
 exception := fun x => x.2.higherRuleApplies≠some false ∨
          (d.op≠.exclude ∧ x.2.applicableIRCDate≠some 20250101)
 outside := fun x => match x.1 with
    | none => .review
    | some false => .outside
    | some true => .effect (.reference .outside)
 ordinary := fun _ => .effect (.reference (selfReference d))
 special := fun x => .effect (.reference (match x.2.higherRuleApplies with
    | none => .reviewPriority
    | some true => .yields
    | some false => .reviewEdition))

theorem all_cases_of_reference (r : Express) (g : Option Bool) (p : AtPoint) :
  let spec := localReference r.direction
  Rules.Clauses (spec.applies (g,p)) (spec.exception (g,p))
   (spec.outside (g,p)) (spec.ordinary (g,p)) (spec.special (g,p)) (referenceDecision r g p) := by
   have day : Incorporation.specified 2025 false=some 20250101 := rfl
   rw [from_one_sentence]
   cases g with
   | none => simp [localReference,Rules.Clauses]
   | some b =>
     cases b
     · simp [localReference,Rules.Clauses]
     · simp only [localReference,Rules.Clauses,resolvePoint,←entire_target,day]
       cases h : p.higherRuleApplies with
       | none => simp
       | some flag => cases flag <;> simp [selfReference] <;> grind

variable (source : Express → Paragraphs.Page)

/-- This standard requires the complete text, exact version
    and specific reference semantics for the named corpus.
    It is independent of external legal approval. -/
def referenceStandard : Approval := fun a y spec =>
 ∃ r, (source r).model.sectionVersion=a ∧ (source r).model.year=y ∧ y=2025 ∧
       (source r).body.map Prod.snd = [r.direction.text] ∧ spec=localReference r.direction

def exactSource :=
  ∀ r, (source r).model.year=2025 ∧ (source r).body.map Prod.snd=r.rule.words

def modelForReference (r : Express) : Draft where
 sectionVersion := (source r).model.sectionVersion
 year := 2025
 spec := localReference r.direction
 evaluate := fun x => referenceDecision r x.1 x.2
 correct := fun x => all_cases_of_reference r x.1 x.2

def referenceCertificate (exact : exactSource source) (r : Express) :
      Certificate (referenceStandard source) :=
   Whole.attest (modelForReference source r)
     ⟨r,rfl,(exact r).1,rfl,((exact r).2.trans (whole_reference_sentence r)),rfl⟩

def referenceKeys := referenceForms.map (fun r => (source r).model.sectionVersion)
def certifiedReferences (exact : exactSource source) :=
   referenceForms.map (referenceCertificate source exact)

theorem for_all_references (exact : exactSource source) (k : Anchor) (y : Nat) :
  Whole.approved (certifiedReferences source exact) k y ↔ y=2025 ∧ k∈referenceKeys source := by
  simp [certifiedReferences,Whole.approved,referenceCertificate,Whole.attest,modelForReference,
        referenceKeys,List.any_eq_true];grind

theorem versions_accounted_for (exact : exactSource source) :
   Whole.complete (referenceKeys source) (certifiedReferences source exact) 2025 := by
  simp only [Whole.complete,Bool.and_eq_true,List.all_eq_true,for_all_references]
  exact ⟨rfl,fun _ h=>⟨True.intro,h⟩⟩
end TaxLaw.ExpenseLaw
