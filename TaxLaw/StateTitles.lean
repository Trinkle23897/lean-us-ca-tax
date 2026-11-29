import TaxLaw.RegisteredPartner
namespace TaxLaw.Assess
open Lean
-- The references adopt specified subsections only. If another statute supplies
-- a different answer, resolve it before using this adoption.
structure Former where
  divorceOrTermination : Bool
  appropriateToMeaningInThisPart : Bool
  deriving Repr,ToJson,FromJson
def readFormer (s : Former) := s.divorceOrTermination && s.appropriateToMeaningInThisPart
theorem after_termination (s : Former) (b : Bool) :
    some (readFormer s) = some b ↔ (b ↔ s.divorceOrTermination ∧ s.appropriateToMeaningInThisPart) := by
  simp [readFormer];grind
def asAdopted {α} (otherwiseProvided : Bool) (result : Option α) :=
   if otherwiseProvided then none else result
theorem interpreted_marriage (p : Paired) (otherwise : Bool) (r : Married) :
    asAdopted otherwise (marry p) = some r ↔ ¬otherwise ∧ MaritalTerms p r := by
   cases otherwise <;> simp [asAdopted,status_by_reference]
structure StateHead where
  householdHead : Bool
  unmarriedPartI : Bool
  deriving Repr,ToJson,DecidableEq
def sameHead (facts : TitleFacts) (otherwiseProvided : Bool) :=
  asAdopted otherwiseProvided ((titleFor facts).map fun r => StateHead.mk r.householdHead r.unmarriedPartI)
def HeadRules (p : TitleFacts) (otherwiseProvided : Bool) (r : StateHead) :=
  ¬otherwiseProvided ∧ ∃ a, TitleRules p a ∧ StateHead.mk a.householdHead a.unmarriedPartI = r
theorem meaning_for_state (p : TitleFacts) (different : Bool) (o : StateHead) :
   sameHead p different = some o ↔ HeadRules p different o := by
   cases different <;> simp [sameHead,HeadRules,asAdopted,Option.map_eq_some_iff,filing_by_definition]
def sameWidow (q : Surviving) : Option Bool :=
   if q.spouse.valid && q.maintenance.paid ≤ q.maintenance.total then some (deceasedSpouse q) else none
def StateWidow (q : Surviving) (w : Bool) :=
   q.spouse.valid ∧ q.maintenance.paid ≤ q.maintenance.total ∧ (w ↔ WidowTerms q)
theorem meaning_of_widow (q : Surviving) (o : Bool) :
    sameWidow q = some o ↔ StateWidow q o := by
  unfold sameWidow StateWidow
  rw [←skipping_no_year]
  split <;> grind
theorem adopted_status (v : TitleFacts) (o : TitleOrder) (h : titleFor v = some o) :
    sameHead v false = some ⟨o.householdHead,o.unmarriedPartI⟩ ∧
    (o.survivingSpouse ↔ ∃ q ∈ v.priorDeath, sameWidow q = some true) := by
  obtain ⟨ok,w,_⟩ := (filing_by_definition ..).1 h
  refine ⟨by simp [sameHead,asAdopted,h],?_⟩
  rw [w]
  cases a : v.priorDeath <;> simp [coherentTitle,a] at ok
  · simp
  · simp [meaning_of_widow,StateWidow];grind
end TaxLaw.Assess
