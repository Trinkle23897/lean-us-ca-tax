import TaxLaw.AttachedIncome
namespace TaxLaw.Assess
open Lean
open TaxCode.Individual (Filing)
def matched (o : TitleOrder) (f : Filing) :=
  match f with
  | .single => o.unmarriedPartI && !o.householdHead && !o.survivingSpouse
  | .mfs | .mfj => !o.unmarriedPartI && !o.survivingSpouse
  | .hoh => o.householdHead
  | .qss => o.survivingSpouse
structure Titled where
  test : TitleFacts
  returnData : Personal.Input
  -- The persons, home, dependents and any §6013 or §18521 election
  -- have been independently reconciled for both jurisdictions.
  matchedPeopleAndElectionsNoRdpOrOverrides : Bool
  deriving ToJson,FromJson,Repr
structure FiledTitle where
  factsImply : TitleOrder
  filing : Filing
  returnLines : Personal.Output
  deriving Repr,ToJson
def designated (u : Titled) := u.returnData.base.household.filing
def consistent (u : Titled) (a : TitleOrder) :=
  u.matchedPeopleAndElectionsNoRdpOrOverrides && matched a (designated u) &&
    !u.test.filerNonresidentAlienAnyTime && !u.test.spouseNonresidentAlienAnyTime &&
    ((designated u == .mfj) == !u.test.status.separateReturn)
def titleReturn (x : Titled) : Except String FiledTitle := do
  let some t := titleFor x.test | throw "Inconsistent marriage, dates or maintenance cost"
  if !consistent x t then
    throw "Reconcile household, dependents, status and §6013/§18521 elections. RDP and dual status need a separate calculation."
  let a ← Personal.calculate x.returnData
  return ⟨t,designated x,a⟩
def titleCodes := [Code.titleTest,.marriedTest,.adoptMarried,.adoptHead,.adoptWidow]
def FiledBoth (x : Titled) (y : FiledTitle) :=
  Personal.calculate x.returnData = .ok y.returnLines ∧
    y.filing = designated x ∧ matched y.factsImply y.filing ∧
    Gives .titleTest (.title x.test) (.title y.factsImply) ∧
    (∃ v, Gives .marriedTest (.pair x.test.status) (.married v) ∧
          Gives .adoptMarried (.pairCA x.test.status false) (.married v)) ∧
    Gives .adoptHead (.headCA x.test false)
          (.head ⟨y.factsImply.householdHead,y.factsImply.unmarriedPartI⟩) ∧
    (y.factsImply.survivingSpouse ↔ ∃ q ∈ x.test.priorDeath, Gives .adoptWidow (.widow q) (.surviving true))
theorem agreed_titles (x : Titled) (y : FiledTitle) (ok : titleReturn x = .ok y) : FiledBoth x y := by
  unfold titleReturn at ok
  cases h : titleFor x.test <;> simp [h] at ok
  rename_i p
  cases c : consistent x p <;> simp [c,Bind.bind,Except.bind] at ok
  cases k : Personal.calculate x.returnData <;> simp [k,Functor.map,Except.map] at ok
  subst y
  obtain ⟨a,b⟩ := adopted_status _ _ h
  have w := (filing_by_definition ..).1 h
  have m : (marry x.test.status).isSome := by
     have d := w.1
     simp [coherentTitle] at d;exact d.1.1
  obtain ⟨v,g⟩ := Option.isSome_iff_exists.mp m
  have z := (status_by_reference ..).1 g
  refine ⟨k,rfl,?_,?_,⟨v,?_,?_⟩,?_,?_⟩
  · simp only [consistent,Bool.and_eq_true] at c;exact c.1.1.1.2
  · rw [accepted];exact ⟨p,w,rfl⟩
  · rw [accepted];exact ⟨v,z,rfl⟩
  · rw [accepted];exact ⟨v,⟨by decide,z⟩,rfl⟩
  · rw [accepted];exact ⟨_,(meaning_for_state ..).1 a,rfl⟩
  · simpa [accepted,findRule,ByText.fromRule,←meaning_of_widow] using b
end TaxLaw.Assess
