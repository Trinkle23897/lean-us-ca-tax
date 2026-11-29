import TaxLaw.IncomeAccumulatedInCalifornia
namespace TaxLaw.FiduciaryLaw
open Lean
open California (Date)

theorem charge_or_no_inclusion (x : Accrued) (v : Option Recognition) :
    some (assessArrear x)=some v ↔
     (v=none ∧ ¬SubdivisionB x ∧ ¬SubdivisionA x) ∨
     (∃ r, v=some r ∧ AllocatedState x r) := by
  have covered : (∃ r, assessArrear x=some r) ↔ SubdivisionB x ∨ SubdivisionA x := by
    constructor
    · rintro ⟨r,h⟩
      rcases (state_instead_of_throwback x r).mp h with b | a
      · exact Or.inl b.1
      · exact Or.inr a.1
    · rintro (b | a)
      · refine ⟨⟨x.caIncome+x.otherIncome, min 6 (1+x.yearsAccumulatedBeforeCurrent),true⟩,?_⟩
        exact (state_instead_of_throwback ..).mpr (Or.inl ⟨b,rfl,rfl,rfl⟩)
      · refine ⟨⟨x.caIncome+if normalResident x then x.otherIncome else 0,1,false⟩,?_⟩
        rw [state_instead_of_throwback, AllocatedState]
        right; simp [a];grind
  cases v
  · cases e : assessArrear x <;> simp [e] at covered ⊢ <;> grind
  · simp [state_instead_of_throwback]

inductive HistoricalRule where
  | amended17742And17745
  | priorTextsNoInference
  deriving Repr, ToJson, DecidableEq

def amendmentDay (yearBegan : Date) : Option HistoricalRule :=
  if !yearBegan.valid then none
  else some (if yearBegan.stamp>19621231 then .amended17742And17745 else .priorTextsNoInference)

theorem choose_by_opening_day (d : Date) (r : HistoricalRule) :
    amendmentDay d=some r ↔ d.valid ∧
      ((19621231<d.stamp ∧ r=.amended17742And17745) ∨
       (d.stamp≤19621231 ∧ r=.priorTextsNoInference)) := by
  simp [amendmentDay];grind
end TaxLaw.FiduciaryLaw
