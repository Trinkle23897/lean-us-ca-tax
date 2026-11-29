import TaxLaw.DeductionUnder193
namespace TaxLaw.MinimumLaw
open Lean
inductive ForeignRule where
  | intangible263 | development616 | exploration617
  deriving DecidableEq,Repr,ToJson,FromJson

structure CostAbroad where
  outsideUS : Bool
  expenseWithinStatutoryCategoryVerified : Bool
  oilGasOrGeothermalWell : Bool
  nonproductiveWell : Bool
  electionForCostDepletion : Bool
  amount : Nat
  paidOrIncurredYear : Nat
  computingYear : Nat
  deriving Repr,ToJson,FromJson

def foreignCategory (rule : ForeignRule) (p : CostAbroad) :=
  p.outsideUS && p.expenseWithinStatutoryCategoryVerified &&
  (if rule = .intangible263 then p.oilGasOrGeothermalWell && !p.nonproductiveWell
   else !p.oilGasOrGeothermalWell)

inductive ForeignCost where
  | seekOtherRule
  | addFor611Only (wholeDollars : Nat)
  | deductOneYear (tenthsOfDollar : Nat)
  deriving DecidableEq,Repr,ToJson

def foreignProject (k : ForeignRule) (p : CostAbroad) :=
  if !foreignCategory k p then ForeignCost.seekOtherRule
  else if p.electionForCostDepletion then
    .addFor611Only (if p.computingYear == p.paidOrIncurredYear then p.amount else 0)
  else .deductOneYear (if p.paidOrIncurredYear ≤ p.computingYear &&
                            p.computingYear < p.paidOrIncurredYear+10 then p.amount else 0)

def TimingAbroad (k : ForeignRule) (p : CostAbroad) : ForeignCost → Prop
  | .seekOtherRule => ¬foreignCategory k p
  | .addFor611Only n => foreignCategory k p ∧ p.electionForCostDepletion ∧
      n = if p.computingYear = p.paidOrIncurredYear then p.amount else 0
  | .deductOneYear n => foreignCategory k p ∧ ¬p.electionForCostDepletion ∧
      n = if p.paidOrIncurredYear ≤ p.computingYear ∧ p.computingYear - p.paidOrIncurredYear ≤ 9
          then p.amount else 0

theorem ten_years_or_basis (k : ForeignRule) (p : CostAbroad) (v : ForeignCost) :
    some (foreignProject k p) = some v ↔ TimingAbroad k p v := by
  cases v <;> simp [TimingAbroad,foreignProject] <;> grind

theorem nonproductive_well (x : CostAbroad) (h : x.nonproductiveWell) :
    foreignProject .intangible263 x = .seekOtherRule := by
  simp [foreignProject,foreignCategory,h]

def foreignCost (well elect : Bool) : CostAbroad :=
  ⟨true,true,well,false,elect,95011,2025,2025⟩

inductive Well where
  | oil | gas | geothermal
  deriving DecidableEq,Repr,ToJson,FromJson

def excludedIDC (p : Well × California.Date) :=
  if p.2.valid then some (p.1 != .geothermal && p.2.year ≥ 2024) else none

theorem date_is_payment_or_accrual (p : Well × California.Date) (v : Bool) :
    excludedIDC p = some v ↔ p.2.valid ∧
      (v = true ↔ p.1 ∈ [Well.oil,.gas] ∧ p.2.year ≥ 2024) := by
  obtain ⟨k,d⟩ := p
  cases k <;> cases v <;> simp [excludedIDC]

inductive Substitution59 where
  | circulation24364 | former24423 | separateAuthority
  deriving DecidableEq,Repr,ToJson

/-- References in §23459(c). The reference to former §24423
    supplies no current authority to expense costs in 2025. -/
def changesFor59 (k : Alt.Expense) : Substitution59 :=
  if k = .circulation then .circulation24364
  else if k = .drilling then .former24423 else .separateAuthority

theorem state_references (k : Alt.Expense) (v : Substitution59) :
    some (changesFor59 k) = some v ↔
      (v = .circulation24364 ↔ k = .circulation) ∧ (v = .former24423 ↔ k = .drilling) := by
  cases v <;> simp [changesFor59] <;> grind
end TaxLaw.MinimumLaw
