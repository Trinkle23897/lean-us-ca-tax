import TaxLaw.BusinessIncomeAndLimits
import TaxLaw.MachineReturn
namespace TaxLaw.ExpenseLaw
open Lean
open Machine (Year Split First Object ceiling)
deriving instance Repr, ToJson, FromJson for First

/-- Phase-out uses all qualifying purchase costs, not just
    amounts selected for expensing. For California, carry
    refers to the law when each prior item entered service. -/
def capacity179 (ca : Bool) (x : Year) :=
   min (ceiling ca x.qualifyingPurchases) x.activeIncomeExcluding179.toNat

def byExpense (ca : Bool) (x : Year) : Option Split :=
  if Machine.valid ca x then some (Machine.split ca x) else none

def ExpensesFit (ca : Bool) (x : Year) (v : Split) :=
  x.newElection≤x.qualifyingPurchases ∧ x.newElection≤ceiling ca x.qualifyingPurchases ∧
  v.current+v.carryFromCurrent=x.newElection ∧
  v.prior+v.carryFromPrior=x.unexpiredCarry ∧
  v.current+v.prior=min (capacity179 ca x) (x.newElection+x.unexpiredCarry) ∧
  (0<v.carryFromCurrent → v.prior=0)

theorem earliest_available_expense (ca : Bool) (x : Year) (v : Split) :
    byExpense ca x=some v ↔ ExpensesFit ca x v := by
  cases v
  simp [byExpense,Machine.valid,Machine.split,ExpensesFit,capacity179];omega

theorem phase_out_each_dollar (ca : Bool) (cost v : Nat) :
   some (ceiling ca cost)=some v ↔
    let lower := if ca then 200000 else 4000000
    let limit := if ca then 25000 else 2500000
    (cost≤lower ∧ v=limit) ∨
    (lower<cost ∧ cost<lower+limit ∧ v+cost=lower+limit) ∨
    (lower+limit≤cost ∧ v=0) := by
  cases ca <;> simp [ceiling] <;> omega

/-- Object denotes the disjoint category after qualification
    and business-use tests. Qualified expansion real property
    and software here are eligible only by the federal extension. -/
def property179 (ca : Bool) (x : Object × Nat) := Machine.eligibleCost ca x.1 x.2

theorem object_and_ceiling (ca : Bool) (x : Object × Nat) (y : Nat) :
    some (property179 ca x)=some y ↔
      (x.1=.ineligible ∧ y=0) ∨
      (x.1=.tangible1245 ∧ y=x.2) ∨
      (x.1=.suv ∧ y=min x.2 (if ca then 25000 else 31300)) ∨
      ((x.1=.lodgingExpansion ∨ x.1=.expansionRealProperty ∨ x.1=.offShelfSoftware) ∧
        y=if ca then 0 else x.2) := by
  unfold property179
  cases x.1 <;> simp [Machine.eligibleCost,eq_comm]

def alternativeAllowance (p : First) :=
  p.tangiblePersonalDepreciablePurchasedForTrade ∧ p.acquired≥19590101 ∧ p.life≥6

theorem first_year_twenty (x : First) (n : Nat) :
   some (Machine.additional x)=some n ↔
    let selected := min x.selectedBasisExcludingSubstitutedCost (10000-x.othersInGroupSelected)
    (¬alternativeAllowance x ∧ n=0) ∨
    (alternativeAllowance x ∧ n≤2000 ∧ 5*n≤selected+2 ∧ selected+2<5*(n+1)) := by
  simp [Machine.additional,alternativeAllowance];grind

def excessAbove (i : Nat) : Year := (Machine.income i).facts
end TaxLaw.ExpenseLaw
