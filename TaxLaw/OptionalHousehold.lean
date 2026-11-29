import TaxLaw.OptionalSum
import TaxLaw.TaxDeduction
namespace TaxLaw.OptionalSales
open Lean
open TaxCode.Individual

inductive Election where | income | receipts | table
  deriving Repr,DecidableEq,ToJson,FromJson

def permitted (us : Election) (mfs : Bool) (spouse : Option Election) :=
  if !mfs then spouse.isNone else
  match spouse with
  | none => false
  | some k => us == .income || k == .income || us == k

theorem separate_sales (e s : Election) (sales : e ≠ .income) (sold : s ≠ .income) :
    permitted e true (some s) = true ↔ e = s := by simp [permitted,sales,sold]

theorem separate_unresolved (e : Election) : permitted e true none = false := rfl

-- Income is the taxpayer's own line 11b, inclusive of any community
-- amount properly allocated to that return. No rollover in line 1.
structure BeyondAGI where
  taxExemptInterest : Nat
  socialSecurityNotTaxable : Nat
  otherRetirementExcludedIncludingRollovers : Nat
  rollovers : Nat
  otherNotTaxable : Nat
  deriving DecidableEq,Repr,ToJson,FromJson

def totalIncome (agi : Int) (z : BeyondAGI) : Int :=
  agi+z.taxExemptInterest+z.socialSecurityNotTaxable+
    z.otherRetirementExcludedIncludingRollovers-z.rollovers+z.otherNotTaxable

theorem rollover_ignored (agi : Int) (z : BeyondAGI) (add : Nat) :
    totalIncome agi {z with
      rollovers := z.rollovers+add,
      otherRetirementExcludedIncludingRollovers := z.otherRetirementExcludedIncludingRollovers+add} =
    totalIncome agi z := by unfold totalIncome; dsimp; omega

structure Facts where
  status : Filing
  agi : Int
  excluded : BeyondAGI
  pageOneDependents : Nat
  nonjointSpouseEligible501 : Bool
  otherSeparateElection : Option Election
  deriving DecidableEq,Repr,ToJson,FromJson

def covered (f : Facts) := f.pageOneDependents +
  if f.status == .mfj || f.nonjointSpouseEligible501 then 1 else 0

theorem family_size (z : Facts) :
    covered {z with status := .mfj} = z.pageOneDependents+1 ∧
    covered {z with status := .mfs, nonjointSpouseEligible501 := false} = z.pageOneDependents := by
  simp [covered]

structure Record where
  firstDayHere : Place
  changes : List Move
  charges : List Charge
  salesTableFactsAndAllSpecifiedPaymentsVerified : Bool
  fullActualReceiptsVerified : Bool
  election : Election
  deriving FromJson,ToJson,Repr

def usable (f : Facts) (r : Record) :=
  r.salesTableFactsAndAllSpecifiedPaymentsVerified &&
  (r.election != .receipts || r.fullActualReceiptsVerified) &&
  decide (0 ≤ totalIncome f.agi f.excluded) &&
  f.excluded.rollovers ≤ f.excluded.otherRetirementExcludedIncludingRollovers &&
  (!f.nonjointSpouseEligible501 || f.status == .mfs || f.status == .hoh) &&
  permitted r.election (f.status == .mfs) f.otherSeparateElection &&
  r.charges.all reconciled && decide (r.charges.map Charge.id).Nodup

theorem one_charge (f : Facts) (r : Record)
    (ok : usable f r) (e : r.election = .receipts) :
    (r.charges.map Charge.id).Nodup ∧ (∀ q ∈ r.charges, reconciled q) ∧
      r.fullActualReceiptsVerified := by
  simp only [usable,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,e,bne_self_eq_false,
    Bool.false_or] at ok
  grind
end TaxLaw.OptionalSales
