import TaxLaw.CheckCorporateCharterPayment
import TaxLaw.CheckCorporatePartDefinitions

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Commencing
open California (Date)

inductive OldChapter where
  | firstTaxYear | differentFormationYear | fromSourceIncome
  deriving Repr, DecidableEq, ToJson, FromJson

structure FirstBusiness where
  firstCommencedCalifornia : Date
  inFirstTaxableYear : Bool
  inYearIncorporatedOrQualified : Bool
  previouslySubjectToChapter3 : Bool
  deriving Repr, ToJson, FromJson

/-- §23224 has express priority. §23223 expressly addresses a
    different incorporation or qualification year. -/
def provision (x : FirstBusiness) : Option OldChapter :=
  if x.firstCommencedCalifornia.year ≥ 1972 then none
  else if x.previouslySubjectToChapter3 then some .fromSourceIncome
  else if !x.inYearIncorporatedOrQualified then some .differentFormationYear
  else if x.inFirstTaxableYear then some .firstTaxYear else none

def PreviousStart (x : FirstBusiness) (k : OldChapter) :=
  x.firstCommencedCalifornia.year < 1972 ∧
  match k with
  | .fromSourceIncome => x.previouslySubjectToChapter3
  | .firstTaxYear => x.inFirstTaxableYear ∧ x.inYearIncorporatedOrQualified ∧ ¬x.previouslySubjectToChapter3
  | .differentFormationYear => ¬x.inYearIncorporatedOrQualified ∧ ¬x.previouslySubjectToChapter3

theorem last_eligible_year (x : FirstBusiness) (k : OldChapter) :
    provision x = some k ↔ PreviousStart x k := by
  cases k <;> simp [provision,PreviousStart] <;> grind

structure HistoricalCosts where
  firstTwelveMonthsInBusinessAndPeriod : Bool
  secondTaxPeriodTwelveMonths : Bool
  secondBusinessTwelveMonths : Bool
  ceasedUnder23332DuringSecond : Bool
  firstYearMeasuredTax : Nat
  minimumPaidOnEntry : Nat
  section23153PayableFirstYear : Nat
  firstIncomeAtSecondLawAndRate : Nat
  secondIncomeAtSecondLawAndRate : Nat
  secondIncomeAtThirdLawAndRate : Nat
  minimumSecondYear : Nat
  exceptionalExitTax23332 : Option Nat
  deriving Repr, ToJson, FromJson

def firstCredit (k : OldChapter) (x : HistoricalCosts) :=
  if k == .firstTaxYear then x.minimumPaidOnEntry else x.section23153PayableFirstYear

/-- Appeal of Ebee, 74-SBE-002 n. 2. After a full first year of
    business a corporation is no longer a commencing corporation for
    §23222a. A valid §23332 exit determination governs its own cases. -/
def taxSecond (x : HistoricalCosts) : Option Nat :=
  if x.ceasedUnder23332DuringSecond then x.exceptionalExitTax23332
  else if x.firstTwelveMonthsInBusinessAndPeriod then some x.firstIncomeAtSecondLawAndRate
  else if !x.secondTaxPeriodTwelveMonths || !x.secondBusinessTwelveMonths then
    some (max x.minimumSecondYear x.secondIncomeAtSecondLawAndRate)
  else some (max x.firstIncomeAtSecondLawAndRate x.secondIncomeAtSecondLawAndRate)

def SecondMeasure (x : HistoricalCosts) (v : Nat) :=
  (x.ceasedUnder23332DuringSecond ∧ x.exceptionalExitTax23332 = some v) ∨
  (¬x.ceasedUnder23332DuringSecond ∧
    ((x.firstTwelveMonthsInBusinessAndPeriod ∧ v = x.firstIncomeAtSecondLawAndRate) ∨
    (¬x.firstTwelveMonthsInBusinessAndPeriod ∧
      ((x.secondTaxPeriodTwelveMonths ∧ x.secondBusinessTwelveMonths ∧
          v = max x.secondIncomeAtSecondLawAndRate x.firstIncomeAtSecondLawAndRate) ∨
       (¬(x.secondTaxPeriodTwelveMonths ∧ x.secondBusinessTwelveMonths) ∧
          v = max x.secondIncomeAtSecondLawAndRate x.minimumSecondYear)))))

theorem second_period_basis (x : HistoricalCosts) (v : Nat) :
    taxSecond x = some v ↔ SecondMeasure x v := by
  simp [taxSecond, SecondMeasure, Nat.max_comm]
  grind

inductive TransitionCost where
  | wholeFirstYearUnderChapter3BothFollowingReturnsDueMonth3Day15AfterSecond
      (second third : Nat)
  | returnWithinTwoMonthsAndFifteenDaysOfClose
      (firstBalance : Nat) (advanceOnOrdinaryScheduleThenAdjustSecond : Option Nat)
      (secondTax secondBalance : Nat) (thirdUsingSecondIncome : Option Nat)
  deriving Repr, DecidableEq, ToJson

def cost (k : OldChapter) (x : HistoricalCosts) : Option TransitionCost :=
  if k == .fromSourceIncome then
    some (.wholeFirstYearUnderChapter3BothFollowingReturnsDueMonth3Day15AfterSecond
      x.secondIncomeAtSecondLawAndRate x.secondIncomeAtThirdLawAndRate)
  else
    let advance := if x.firstTwelveMonthsInBusinessAndPeriod
      then none else some x.firstIncomeAtSecondLawAndRate
    let third := if x.secondTaxPeriodTwelveMonths && !x.ceasedUnder23332DuringSecond &&
        (x.firstTwelveMonthsInBusinessAndPeriod || x.secondBusinessTwelveMonths)
      then some x.secondIncomeAtThirdLawAndRate else none
    (taxSecond x).map fun charge =>
      .returnWithinTwoMonthsAndFifteenDaysOfClose (x.firstYearMeasuredTax - firstCredit k x)
          advance charge (charge - advance.getD 0) third

def EarlierMeasure (k : OldChapter) (x : HistoricalCosts) : TransitionCost → Prop
  | .wholeFirstYearUnderChapter3BothFollowingReturnsDueMonth3Day15AfterSecond b c =>
      k = .fromSourceIncome ∧ b = x.secondIncomeAtSecondLawAndRate ∧ c = x.secondIncomeAtThirdLawAndRate
  | .returnWithinTwoMonthsAndFifteenDaysOfClose a pre charge b next =>
    k ≠ .fromSourceIncome ∧ SecondMeasure x charge ∧
    (a = if k = .differentFormationYear then x.firstYearMeasuredTax - x.section23153PayableFirstYear
          else x.firstYearMeasuredTax - x.minimumPaidOnEntry) ∧
    (pre = if ¬x.firstTwelveMonthsInBusinessAndPeriod
           then some x.firstIncomeAtSecondLawAndRate else none) ∧
    b + min charge (pre.getD 0) = charge ∧
    (next = if ¬x.secondTaxPeriodTwelveMonths ∨ x.ceasedUnder23332DuringSecond ∨
         (¬x.firstTwelveMonthsInBusinessAndPeriod ∧ ¬x.secondBusinessTwelveMonths)
            then none else some x.secondIncomeAtThirdLawAndRate)

theorem prepayment_credits (k : OldChapter) (x : HistoricalCosts) (t : TransitionCost) :
    cost k x = some t ↔ EarlierMeasure k x t := by
  cases t <;> cases k <;>
    simp [cost, EarlierMeasure,firstCredit,Option.map_eq_some_iff,←second_period_basis] <;> grind

def startingGap := "核实首次经营日期、按各年法律税率计算的数额及退出时的§23332税额"

structure Initial where
  business : FirstBusiness
  previousClaimMeasures : Option HistoricalCosts
  deriving Repr, ToJson, FromJson

def adjust (k : OldChapter) (x : Initial) :=
  requireFacts x.business.firstCommencedCalifornia.valid startingGap <|
   if provision x.business == some k then
     finding startingGap (x.previousClaimMeasures.bind (cost k)) else .outside

def Historical (k : OldChapter) (x : Initial) (y : Outcome TransitionCost) :=
  Supported x.business.firstCommencedCalifornia.valid startingGap
    ((¬ PreviousStart x.business k ∧ y = .outside) ∨
     (PreviousStart x.business k ∧ Finding startingGap (fun t =>
         ∃ m, x.previousClaimMeasures = some m ∧ EarlierMeasure k m t) y)) y

theorem pre1972_adjustment (k : OldChapter) (x : Initial) (y : Outcome TransitionCost) :
    adjust k x = y ↔ Historical k x y := by
  have a (t : TransitionCost) : x.previousClaimMeasures.bind (cost k) = some t ↔
       ∃ m, x.previousClaimMeasures = some m ∧ EarlierMeasure k m t := by
    simp [Option.bind_eq_some_iff,prepayment_credits]
  apply supported Iff.rfl
  simp [←last_eligible_year,←found a]
  grind

def before1972 (k : OldChapter) :=
  rule (Historical k) (adjust k) (pre1972_adjustment k)
   ⟨⟨⟨2025,3,1⟩,true,k != .differentFormationYear,k == .fromSourceIncome⟩,none⟩

theorem startups_2025 (p : Initial) (k : OldChapter)
    (v : p.business.firstCommencedCalifornia.valid)
    (year : p.business.firstCommencedCalifornia.year = 2025) :
    adjust k p = .outside := by simp [adjust,requireFacts,provision,v,year]

theorem full_first_year_and_special_exit :
    let a : HistoricalCosts := ⟨true,true,false,false,80,20,20,100,50,51,20,none⟩
    cost .firstTaxYear a = some (.returnWithinTwoMonthsAndFifteenDaysOfClose 60 none 100 100 (some 51)) ∧
    taxSecond {a with firstTwelveMonthsInBusinessAndPeriod := false} = some 50 ∧
    taxSecond {a with
      firstTwelveMonthsInBusinessAndPeriod := false, ceasedUnder23332DuringSecond := true,
      exceptionalExitTax23332 := some 30} = some 30 := by decide +kernel

end Commencing
end TaxLaw.CheckCorporate
