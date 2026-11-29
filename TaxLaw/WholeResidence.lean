import TaxLaw.CalendarYear
namespace TaxLaw.Assess
open Lean
open Residency
private theorem all_legs {α β} (f : α → Option β) (ys : List α) :
   (ys.mapM f).isSome ↔ ∀ p ∈ ys, (f p).isSome := by
  induction ys with
  | nil => simp
  | cons a as ih =>
     rw [List.mapM_cons,List.forall_mem_cons,←ih]
     cases f a <;> cases as.mapM f <;> simp
private theorem result_at {α β} (f : α → Option β) (xs : List α) (ys : List β) (y : β)
    (known : xs.mapM f = some ys) : y ∈ ys ↔ ∃ a ∈ xs, f a = some y := by
  induction xs generalizing ys with
  | nil => simp_all
  | cons a as ih =>
     rw [List.mapM_cons] at known
     cases h : f a <;> cases t : as.mapM f <;> simp [h,t] at known
     subst ys; simp [ih _ t,h,eq_comm]
theorem two_portions (m : YearHere) (f : Bool) : partYear m = some f ↔ ChangesStatus m f := by
  unfold partYear ChangesStatus;rw [←all_legs]
  cases hs : m.periods.mapM (during m.presumption) with
  | none => simp
  | some xs =>
    rw [←result_at _ _ _ true hs,←result_at _ _ _ false hs]
    cases f <;> simp [bothKinds]

structure DuringYear where
  segment : Leg
  taxableReceipts : List ResidencyFlow.Payment
  deriving Repr,ToJson,FromJson
structure Employment where
  age : Nat
  annual : Presumption
  daysEarning : List DuringYear
  payroll : Wages.W2
  usResidentSingleTaxableIncomeAndSourcesVerifiedNoOtherClaims : Bool
  deriving Repr,ToJson,FromJson
def yearFacts (e : Employment) : YearHere := ⟨e.annual,e.daysEarning.map DuringYear.segment⟩
def periodsToTax (x : DuringYear) : ResidencyFlow.Period :=
  ⟨x.segment.days.count,factsFor x.segment,x.taxableReceipts⟩
def employmentBook (x : Employment) : ResidencyFlow.Timeline :=
  ⟨x.age,x.annual,x.daysEarning.map periodsToTax,x.payroll,
    x.usResidentSingleTaxableIncomeAndSourcesVerifiedNoOtherClaims⟩
structure EmploymentResult where
  daysEmploymentConsidered : List (Option Nat)
  changedStateResidence : Bool
  sourced : ResidencyFlow.Result
  deriving Repr,ToJson
def relevantRun (x : DuringYear) :=
  match x.segment.departure with
  | .employed y | .accompanying _ _ y => some y.span.count
  | .other => none
def workYear (x : Employment) : Except String EmploymentResult := do
  let some moved := partYear (yearFacts x)
    | throw "Check each date, continuity, statutory presumption, purpose and return visit. A missed safe harbor alone does not establish residence."
  let result ← ResidencyFlow.file (employmentBook x)
  return ⟨x.daysEarning.map relevantRun,moved,result⟩
theorem on_california_return (e : Employment) (v : EmploymentResult) (ok : workYear e = .ok v) :
   ChangesStatus (yearFacts e) v.changedStateResidence ∧
   ResidencyFlow.file (employmentBook e) = .ok v.sourced ∧
   ((employmentBook e).periods.map ResidencyFlow.Period.days).sum = 365 := by
  unfold workYear at ok
  cases f : partYear (yearFacts e) <;> simp [f] at ok
  cases k : ResidencyFlow.file (employmentBook e) <;> simp [k,Functor.map,Except.map] at ok
  subst v
  have a := (two_portions ..).1 f
  have n := covered_year _ a.1
  exact ⟨a,rfl,by simpa [employmentBook,yearFacts,List.map_map,Function.comp_def,periodsToTax] using n⟩
end TaxLaw.Assess
