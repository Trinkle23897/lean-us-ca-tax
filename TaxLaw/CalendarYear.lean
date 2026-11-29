import TaxLaw.EmploymentInterval
namespace TaxLaw.Assess
open Lean
open Residency
def start := civilDay ⟨2025,1,1⟩
def endOfYear := civilDay ⟨2026,1,1⟩
def extendsTo (a b : Nat) : List Days → Bool
  | [] => a == b
  | r::rs => r.valid && a == civilDay r.first && extendsTo (civilDay r.last + 1) b rs
theorem no_missing_days (a b : Nat) (ds : List Days) (ok : extendsTo a b ds) :
    (ds.map Days.count).sum + a = b ∧ orderedVisits a ds ∧
      (∀ k, a ≤ k → k < b → ∃ d ∈ ds, civilDay d.first ≤ k ∧ k ≤ civilDay d.last) := by
  induction ds generalizing a with
  | nil => simp [extendsTo] at ok; simp [orderedVisits,ok]
  | cons d ds ih =>
    simp only [extendsTo,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨n,r,w⟩ := ih _ ok.2
    have e : civilDay d.first ≤ civilDay d.last := by simp [Days.valid] at ok; grind
    refine ⟨?_,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,Days.count];omega
    · simp [orderedVisits,ok.1.1,ok.1.2,r]
    · intro k lo hi
      by_cases h : k ≤ civilDay d.last
      · exact ⟨d,by simp,by omega,h⟩
      · obtain ⟨t,inIt,lower,upper⟩ := w k (by omega) hi
        exact ⟨t,by simp [inIt],lower,upper⟩
theorem covered_year (periods : List Leg) (h : extendsTo start endOfYear (periods.map Leg.days)) :
    ((periods.map Leg.days).map Days.count).sum = 365 := by
  have yes := (no_missing_days _ _ _ h).1
  have complete : endOfYear = start+365 := by decide +kernel
  omega
-- §17016 supplies a rebuttable presumption. Months on different
-- visits must be aggregated under the applicable counting convention.
theorem only_presumption (e : Presumption) :
  presumed e = some true ↔ e.moreThanNineMonths ∧ ¬e.satisfactoryTemporaryEvidence := by
  simp [presumed,California.Sourcing.presumedResident]
def during (annual : Presumption) (p : Leg) : Option Bool :=
  if legDates p then finalStatus annual (factsFor p) else none
theorem nonresident_during (m : Presumption) (p : Leg) :
    during m p = some false ↔
    (localStatus p = some .safeHarbor ∨ localStatus p = some .ordinaryNonresident) ∧
    (¬m.moreThanNineMonths ∨ m.satisfactoryTemporaryEvidence) := by
  cases a : legDates p <;> cases b : determine 2025 (factsFor p) <;>
    simp [during,finalStatus,localStatus,Finding.resident,presumed,California.Sourcing.presumedResident,
          a,b] <;> grind
structure YearHere where
  presumption : Presumption
  periods : List Leg
  deriving Repr,ToJson,FromJson
def bothKinds (s : List Bool) := s.contains true && s.contains false
def partYear (m : YearHere) : Option Bool :=
  if extendsTo start endOfYear (m.periods.map Leg.days) then
    (m.periods.mapM (during m.presumption)).map bothKinds
  else none
def ChangesStatus (m : YearHere) (part : Bool) :=
  extendsTo start endOfYear (m.periods.map Leg.days) ∧
    (∀ p ∈ m.periods, (during m.presumption p).isSome) ∧
    (part ↔ (∃ p ∈ m.periods, during m.presumption p = some true) ∧
            (∃ p ∈ m.periods, during m.presumption p = some false))
end TaxLaw.Assess
