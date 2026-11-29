import TaxLaw.InitialYears
namespace TaxLaw.EnterpriseLaw
open Lean
open Franchise CorpContact
deriving instance Repr,ToJson,FromJson for Military,FormedFor,Special,Formation,Receipts,OldFormation
structure SubjectFirm where
  activities : Corp.Activities
  doingHere : Bool
  exclusions : Special
  deriving Repr,ToJson,FromJson
def minimumFor (c : SubjectFirm) := floor2025 c.activities c.doingHere c.exclusions
def MinimumAmount (c : SubjectFirm) (n : Nat) :=
   let linked := c.activities.incorporatedHere ∨ c.activities.qualifiedHere ∨ c.doingHere
   let exc := excused c.activities c.exclusions
   let reduced := c.activities.incorporatedHere ∧ mining c.exclusions.businessWhenFormed
   (n = 0 ∧ (¬linked ∨ exc)) ∨
   (n = 25 ∧ linked ∧ ¬exc ∧ reduced) ∨
   (n = 800 ∧ linked ∧ ¬exc ∧ ¬reduced)
theorem annual_floor (c : SubjectFirm) (n : Nat) :
    some (minimumFor c) = some n ↔ MinimumAmount c n := by
   have a := franchise_minimum c.activities c.doingHere c.exclusions
   simp only [present,Bool.or_eq_true,or_assoc] at a
   unfold MinimumAmount minimumFor;grind
abbrev OldTax := Nat × Nat × Option California.Date
def OnceIn1999 (x : OldFormation) (m : Option OldTax) :=
   let fits := x.incorporatedAndSecondYearIn1999 ∧ x.domesticOrQualified ∧
      ¬x.earlierTrade ∧ ¬x.avoidanceOnly ∧ x.form = .general ∧ ¬x.subsidiary ∧
         x.reasonableEstimate ≤ 1000000
   (¬fits ∧ m = none) ∨
    (fits ∧ ((groupNet x.group ≤ 1000000 ∧ m = some (500,0,none)) ∨
             (1000000 < groupNet x.group ∧ m = some (500,300,some x.originalDue))))
theorem old_top_up (x : OldFormation) (m : Option OldTax) :
    some (oldRule x) = some m ↔ OnceIn1999 x m := by
   have k := second_year x
   unfold OnceIn1999
   by_cases p : oldRule x = none
   · have f := k.1.mp p;simp only [p,f,not_false_eq_true,true_and,false_and,or_false,Option.some.injEq];exact eq_comm
   · have f := Classical.byContradiction (fun notIt => p (k.1.mpr notIt))
     rw [k.2 f];simp only [f,true_and,Option.some.injEq]
     split <;> grind
structure Increase where
    atStartOfCalendarYear : Nat
    proposedMinimumD1 : Nat
    deriving Repr,ToJson,FromJson
def permittedIncrease (x : Increase) :=
    decide (10*x.proposedMinimumD1 ≤ 11*x.atStartOfCalendarYear)
theorem cap_on_increases (x : Increase) (r : Bool) :
    some (permittedIncrease x) = some r ↔
     (r ↔ x.proposedMinimumD1 ≤ x.atStartOfCalendarYear + x.atStartOfCalendarYear/10) := by
   cases r <;> simp [permittedIncrease] <;> omega
theorem temporary_authority (m : Military) (y : Nat) :
   (mayDefineCessation y ↔ 2020 ≤ y ∧ y < 2030) ∧
    (deployment y m → mayDefineCessation y) := by
    simp [mayDefineCessation,deployment];grind
end TaxLaw.EnterpriseLaw
