import TaxLaw.RestorationBasis
namespace TaxLaw.Assess
open Lean
-- One jointly recomputed pair per tax regime and affected year.
-- A ledger records both direct effects and the indirect years *after*
-- all allowed carrybacks and carryovers are computed. It is needed
-- only in the loss branch. Entries may include a tax increase.
inductive Regime where
  | chapterOne | chapterOne1939OutsideE | subchapter1939OneE | subchapter1939TwoE
  | otherCorrespondingPriorLaw | personalCalifornia | excluded
  deriving DecidableEq,Repr,ToJson,FromJson
def counted (s : Bool) (r : Regime) :=
  if s then r == .personalCalifornia
  else [.chapterOne,.chapterOne1939OutsideE,.subchapter1939TwoE,.otherCorrespondingPriorLaw].contains r
theorem code_of_1939 : counted false .chapterOne1939OutsideE ∧ ¬counted false .subchapter1939OneE ∧
    counted false .subchapter1939TwoE := by decide +kernel
inductive LossClass where | operating | capital
  deriving Repr,DecidableEq,ToJson,FromJson
structure LossEffect where
  classOfLoss : LossClass
  yearOfLoss : Nat
  withinStatutoryPeriodAndAmount : Bool
  derivesFromRemovingPriorItem : Bool
  deriving Repr,ToJson,FromJson

def inComparison (s : Bool) (year : Nat) (p : LossEffect) :=
  p.withinStatutoryPeriodAndAmount && year ≤ 2025 &&
   if p.derivesFromRemovingPriorItem then
      p.yearOfLoss < 2025 && (!s || year ≥ p.yearOfLoss)
   else !s && p.yearOfLoss == 2025 && p.classOfLoss == .operating && year < 2025
def comparisonAllowed (s : Bool) (y : Nat) (p : LossEffect) :=
  p.withinStatutoryPeriodAndAmount ∧
    ((p.derivesFromRemovingPriorItem ∧ p.yearOfLoss < 2025 ∧ (s → p.yearOfLoss ≤ y) ∧ y ≤ 2025) ∨
     (¬p.derivesFromRemovingPriorItem ∧ ¬s ∧ p.yearOfLoss=2025 ∧ p.classOfLoss=.operating ∧ y<2025))
theorem may_carry (s : Bool) (y : Nat) (p : LossEffect) :
   inComparison s y p ↔ comparisonAllowed s y p := by
  cases e : p.derivesFromRemovingPriorItem <;> simp [inComparison,comparisonAllowed,e] <;> grind
def authority (s : Bool) (k : LossClass) : List String :=
  if k == .capital then [if s then "26 USC 1212 as adopted" else "26 USC 1212"]
  else if s then ["17276","17276.1","17276.2","17276.4","17276.5","17276.7"] else ["26 USC 172"]
def afterComparison (credit : Bool) (p : LossEffect) :=
  if credit then (p.classOfLoss,p.yearOfLoss) else (.operating,2025)
theorem origin_for_later_years (p : LossEffect) :
    afterComparison true p = (p.classOfLoss,p.yearOfLoss) ∧
    afterComparison false p = (.operating,2025) := ⟨rfl,rfl⟩
structure YearEffect where
  year : Nat
  under : Regime
  reportedTax : Nat
  adjustedTax : Nat
  attributableSolelyToThisClass : Bool
  lossesUsed : List LossEffect
  deriving Repr,ToJson,FromJson
def rowValid (s credit : Bool) (z : YearEffect) :=
  counted s z.under && z.year > 0 && z.year ≤ 2025 && z.attributableSolelyToThisClass &&
    ((credit && z.year < 2025) || !z.lossesUsed.isEmpty) &&
    z.lossesUsed.all (fun q => q.derivesFromRemovingPriorItem == credit && inComparison s z.year q)
def decrease (years : List YearEffect) : Int :=
  (years.map (fun r => (r.reportedTax:Int)-r.adjustedTax)).sum
def noRepeat (ys : List YearEffect) :=
  let ids := ys.map (fun r => (r.year,r.under))
  ids.eraseDups.length == ids.length
def clean (s credit : Bool) (ys : List YearEffect) :=
  noRepeat ys && ys.all (rowValid s credit) && decrease ys ≥ 0
theorem additional_years_limit (s c : Bool) (ys : List YearEffect) (passed : clean s c ys)
    (a : YearEffect) (included : a ∈ ys) :
    counted s a.under ∧ a.year ≤ 2025 ∧ ∀ b ∈ a.lossesUsed, comparisonAllowed s a.year b := by
  simp only [clean,Bool.and_eq_true,List.all_eq_true] at passed
  have seen := passed.1.2 a included
  simp only [rowValid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at seen
  exact ⟨seen.1.1.1.1.1,seen.1.1.1.2,fun b e => (may_carry ..).1 ((seen.2 b e).2)⟩
theorem no_state_carryback (ys : List YearEffect) (h : clean true false ys) : ys = [] := by
  cases ys with
  | nil => rfl
  | cons a l =>
     simp only [clean,Bool.and_eq_true,List.all_eq_true] at h
     have z := h.1.2 a (by simp)
     cases b : a.lossesUsed <;> simp [rowValid,b,inComparison] at z;grind
end TaxLaw.Assess
