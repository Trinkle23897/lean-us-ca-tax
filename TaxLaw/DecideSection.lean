import TaxLaw.SectionRule
import TaxLaw.References
import TaxLaw.Imposition

namespace TaxLaw.SectionRule
open Whole

/-- The computation and its justification have the same statutory
    identity, fact type and year. Proof fields erase at run time. -/
structure Finding (registry : Registry) (d : Draft) (k : Evidence.Anchor)
    (year : Nat) (facts : d.spec.Case) where
  registered : forVersion registry d k year
  branch : Branch
  effect : d.spec.Effect
  grounds : premise d facts branch
  prescribed : consequence d facts branch = effect
  agrees : d.evaluate facts = effect

variable {registry : Registry} {d : Draft} {k : Evidence.Anchor} {year : Nat}

/-- Check applicability first. If it fails, preserve the specified
    outside outcome, including an unresolved version or missing facts.
    Only then check the model's outer exception. -/
def decideFor (id : forVersion registry d k year) (a : DecidablePred d.spec.applies)
    (e : DecidablePred d.spec.exception) (x : d.spec.Case) : Finding registry d k year x :=
  letI := a x
  let report := fun (b : Branch) (reason : premise d x b) =>
    Finding.mk id b (d.evaluate x) reason (outcome d x b reason).symm rfl
  if active : d.spec.applies x then
    letI := e x
    if special : d.spec.exception x then report .special ⟨active,special⟩
    else report .ordinary ⟨active,special⟩
  else report .outside active

theorem branch_iff {x : d.spec.Case} (v : Finding registry d k year x) (b : Branch) :
    v.branch = b ↔ premise d x b := by
  constructor
  · rintro rfl
    exact v.grounds
  · intro h
    obtain ⟨c,_,_,u⟩ := ((one_reason d x v.effect).mp v.agrees)
    exact (u _ v.grounds).trans (u b h).symm

theorem accepted_result {x : d.spec.Case} (v : Finding registry d k year x)
    (b : Branch) (y : d.spec.Effect) :
    (v.branch = b ∧ v.effect = y) ↔ premise d x b ∧ consequence d x b = y := by
  rw [branch_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h,(outcome d x b h).symm.trans v.agrees⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h,v.agrees.symm.trans (outcome d x b h)⟩

/- These helpers can be selected only if the actual stored predicate
   reduces to the indicated shape. Their arguments are inferred from
   the registered declaration, never from text or submitted results. -/
abbrev governed (g : Option Bool) (b : Bool) : Decidable (g = some true ∧ b = true) :=
  inferInstance
abbrev asserted (b : Bool) : Decidable (b = true) := inferInstance
abbrev denied (b : Bool) : Decidable (b = false) := inferInstance
abbrev eitherTest (a b : Bool) : Decidable (a = true ∨ b = true) := inferInstance
abbrev bothTests (a b : Bool) : Decidable (a = true ∧ b = true) := inferInstance
abbrev different [DecidableEq α] (a b : α) : Decidable (a ≠ b) := inferInstance
abbrev anyMatched (q : References.Section) (x : Incorporation.Context) :
    Decidable (References.anyRule q x) := inferInstanceAs (Decidable (_ ∨ _))
abbrev incomeOverMillion (x : Imposition.StateTax) : Decidable (Imposition.triggered x) :=
  inferInstance
abbrev secondCovered (x : StateLiability.Charge) :
    Decidable (x.secondDelinquentOnSecuredRoll = true ∧ x.kind ≠ .other) := inferInstance
end TaxLaw.SectionRule
