import TaxLaw.StartupCreditsAtExit
namespace TaxLaw.CompanyGroupLaw
open Lean
open CompanyLife (Commences transitionThen nextShort)
deriving instance Repr,ToJson,FromJson for Commences

inductive StartRoute where
   | initial | separateYear | successiveShort | fromIncomeOld | fromIncome
   deriving Repr,DecidableEq

inductive YearChange where
   | firstDueTwoMonthsFifteenDays (firstBalance : Nat) (advanceWithSameDeadlineOnAdjustment : Option Nat)
         (secondTax secondBalance : Nat)
         (thirdBasedOnSecond : Option Nat)
   | duringShortSequence (prepayment measuredTax : Nat) (leavesSequence : Bool)
   | wholeYearChapter3AndBothReturnsDueMonth3Day15AfterSecond (second third : Nat)
   | chapter3ThenTreatNextYearAsFirst23151_1or23183_1
   deriving Repr,DecidableEq,ToJson

/-- Full means both a 12-month taxable year and a full 12 months
    doing business. The first credit is minimum tax prepaid for
    §23222 or tax payable under §23153 for §23223. The rates and
    income measures supplied are those for the specified years. -/
def startupRule (k : StartRoute) (x : Commences) : Option YearChange :=
   match k with
   | .initial | .separateYear =>
      if CompanyLife.startedThen x && x.inFormationYear==(k==.initial) then
        let (a,b,c,d,e,_) := transitionThen x
        some (.firstDueTwoMonthsFifteenDays a (if x.yearOneFull then none else some b)
                 c (if x.yearOneFull then c else d) e)
      else none
   | .successiveShort =>
      if CompanyLife.startedThen x && (!x.yearOneFull || !x.yearTwoFull) then
        let (a,b,c,_) := nextShort x
        some (.duringShortSequence a b (c || x.terminal23332))
      else none
   | .fromIncomeOld =>
      if x.year<1972 && x.chapter3Before then
        some (.wholeYearChapter3AndBothReturnsDueMonth3Day15AfterSecond x.secondMeasured x.secondMeasuredAtThirdRate)
      else none
   | .fromIncome =>
      if x.year≥1972 && x.chapter3Before then
        some .chapter3ThenTreatNextYearAsFirst23151_1or23183_1 else none

def routeHere (x : Commences) (k : StartRoute) : Prop :=
   x.chapter3Before ∧ ((x.year<1972 ∧ k=.fromIncomeOld) ∨ (x.year≥1972 ∧ k=.fromIncome)) ∨
    (x.year<1972 ∧ ¬x.chapter3Before ∧
     ((k=.initial ∧ x.inFormationYear) ∨ (k=.separateYear ∧ ¬x.inFormationYear) ∨
         (k=.successiveShort ∧ (¬x.yearOneFull ∨ ¬x.yearTwoFull))))
   deriving Decidable

def historicalMeasure (x : Commences) : StartRoute → YearChange
   | .fromIncome => .chapter3ThenTreatNextYearAsFirst23151_1or23183_1
   | .fromIncomeOld =>
      .wholeYearChapter3AndBothReturnsDueMonth3Day15AfterSecond x.secondMeasured x.secondMeasuredAtThirdRate
   | .successiveShort =>
      let old := if x.terminal23332 || !x.yearTwoFull then 0 else x.firstMeasuredAtSecondRate
      .duringShortSequence x.firstMeasuredAtSecondRate
        (max x.secondMinimum (max x.secondMeasured old)) (x.terminal23332 || x.yearTwoFull)
   | _ =>
      let first := x.firstMeasuredAtSecondRate
      let amount := if x.yearOneFull then first
                else max (if x.terminal23332 then 0 else first) x.secondMeasured
      .firstDueTwoMonthsFifteenDays (x.firstYearMeasured-x.firstCredit)
         (if x.yearOneFull then none else some first) amount
         (if x.yearOneFull then amount else amount-first)
         (if x.yearTwoFull then some x.secondMeasuredAtThirdRate else none)

theorem rates_and_short_years (k : StartRoute) (x : Commences) (v : Option YearChange) :
   some (startupRule k x)=some v ↔
     (routeHere x k ∧ v=some (historicalMeasure x k)) ∨ (¬routeHere x k ∧ v=none) := by
   cases k <;> simp [startupRule,CompanyLife.startedThen,routeHere,historicalMeasure,
                       transitionThen,nextShort,Bool.or_comm] <;> grind

structure CommencementReturn where
  under23222through23224_5 : Bool
  adjustedTax : Nat
  prepayment : Nat
  deferredSource : Bool
  boardAvoidanceFinding : Bool
  boardReflectionFinding : Bool
  deriving Repr,ToJson,FromJson

def startupBalance (x : CommencementReturn) :=
  (if x.under23222through23224_5 then x.adjustedTax-x.prepayment else 0,
   x.under23222through23224_5 && x.deferredSource && (x.boardAvoidanceFinding || x.boardReflectionFinding))

theorem due_under_18601_and_deferred_redistribution (x : CommencementReturn) (v : Nat × Bool) :
    some (startupBalance x)=some v ↔
     ((x.under23222through23224_5 ∧ x.prepayment<x.adjustedTax ∧ v.1+x.prepayment=x.adjustedTax) ∨
      ((¬x.under23222through23224_5 ∨ x.adjustedTax≤x.prepayment) ∧ v.1=0)) ∧
     (v.2 ↔ x.under23222through23224_5 ∧ x.deferredSource ∧
           (x.boardAvoidanceFinding ∨ x.boardReflectionFinding)) := by
   cases v with
   | mk n b =>
     simp only [startupBalance,Option.some.injEq,Prod.mk.injEq]
     rw [Bool.eq_iff_iff (b:=b)]
     simp;grind

def smallFirstYear (y : Nat) (income formation : Bool) : Commences :=
   ⟨y,formation,income,false,true,false,1200,200,1300,1000,1060,200⟩
end TaxLaw.CompanyGroupLaw
