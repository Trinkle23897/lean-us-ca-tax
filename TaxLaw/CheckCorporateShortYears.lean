import TaxLaw.CheckCorporatePreviousStart

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Commencing

structure Length where
  taxMonths : Nat
  businessMonths : Nat
  deriving Repr, ToJson, FromJson

def Length.withinYear (r : Length) :=
  r.businessMonths ≤ r.taxMonths && r.taxMonths ≤ 12

def Length.full (r : Length) := r.taxMonths == 12 && r.businessMonths == 12

/-- Completed whole months. The current assessment follows the first
    year. The list covers all intervening periods starting at the second. -/
structure LaterYear where
  start : FirstBusiness
  firstPeriod : Length
  completedPeriodsFromSecond : List Length
  current : Length
  netTaxPreviousPeriodAtCurrentRate : Nat
  netTaxCurrentPeriod : Nat
  minimum23153 : Nat
  dissolvedOrWithdrewNow : Bool
  deriving Repr, ToJson, FromJson

def lengthGaps := "核实自开业后第二年起每期经营和纳税月数，计至本期"
def validLengths (x : LaterYear) :=
  x.start.firstCommencedCalifornia.valid &&
  (x.firstPeriod::x.current::x.completedPeriodsFromSecond).all Length.withinYear

/-- This procedure ends at the first full period AFTER a short one. -/
def shortSequence (x : LaterYear) :=
  let run := x.completedPeriodsFromSecond.dropWhile Length.full
  x.start.firstCommencedCalifornia.year < 1972 && !x.firstPeriod.full && !run.any Length.full &&
    (!run.isEmpty || !x.current.full)

def Unbroken : List Length → Length → Prop
  | [], p => ¬p.full
  | t :: ts, p =>
    (t.full ∧ Unbroken ts p) ∨ (¬t.full ∧ ∀ u ∈ ts, ¬u.full)

def Continuing (x : LaterYear) :=
  x.start.firstCommencedCalifornia.year ≤ 1971 ∧ ¬x.firstPeriod.full ∧ Unbroken x.completedPeriodsFromSecond x.current

theorem first_short_may_follow_full (periods : List Length) (p : Length) :
    let run := periods.dropWhile Length.full
    (!run.any Length.full && (!run.isEmpty || !p.full)) ↔ Unbroken periods p := by
  induction periods with
  | nil => simp [Unbroken]
  | cons t ts ih =>
    cases h : t.full <;> simp [List.dropWhile,Unbroken,h] at *
    grind

theorem stops_after_first_full (x : LaterYear) :
    shortSequence x ↔ Continuing x := by
  have h := first_short_may_follow_full x.completedPeriodsFromSecond x.current
  simp [shortSequence,Continuing] at *
  grind

inductive NextStep where
  | noSubsequentYear
  | continueAdvancingFromLastShort
  | leaveShortRegimeAndUseSection23222SecondThirdYears
  deriving Repr, ToJson, DecidableEq

structure ShortAssessment where
  priorIncomePrepaymentOnOrdinarySchedule : Nat
  adjustedTax : Nat
  remainingIfAdvancePaid : Nat
  nextYear : NextStep
  deriving Repr, ToJson, DecidableEq

def shortAmounts (x : LaterYear) : ShortAssessment :=
  let advance := max x.netTaxPreviousPeriodAtCurrentRate x.minimum23153
  let now := max x.netTaxCurrentPeriod x.minimum23153
  let due := if x.current.full && !x.dissolvedOrWithdrewNow then max now advance else now
  let next := if x.dissolvedOrWithdrewNow then NextStep.noSubsequentYear
    else if x.current.full then .leaveShortRegimeAndUseSection23222SecondThirdYears
    else .continueAdvancingFromLastShort
  ⟨advance,due,due-advance,next⟩

def ShortCosts (x : LaterYear) (v : ShortAssessment) :=
  let previous := x.netTaxPreviousPeriodAtCurrentRate
  let current := x.netTaxCurrentPeriod
  v.priorIncomePrepaymentOnOrdinarySchedule = max x.minimum23153 previous ∧
  v.remainingIfAdvancePaid + min v.adjustedTax v.priorIncomePrepaymentOnOrdinarySchedule = v.adjustedTax ∧
  match v.nextYear with
    | .noSubsequentYear => x.dissolvedOrWithdrewNow ∧ v.adjustedTax = max x.minimum23153 current
    | .continueAdvancingFromLastShort => ¬x.dissolvedOrWithdrewNow ∧ ¬x.current.full ∧
        v.adjustedTax = max x.minimum23153 current
    | .leaveShortRegimeAndUseSection23222SecondThirdYears => ¬x.dissolvedOrWithdrewNow ∧ x.current.full ∧
        v.adjustedTax = max x.minimum23153 (max previous current)

theorem short_income_limit (x : LaterYear) (v : ShortAssessment) : shortAmounts x = v ↔ ShortCosts x v := by
  rcases v with ⟨a,b,c,m⟩
  cases m <;> cases d:x.dissolvedOrWithdrewNow <;> cases f:x.current.full <;>
    simp [shortAmounts,ShortCosts,d,f] <;> omega

def shortYear (x : LaterYear) :=
  requireFacts (validLengths x) lengthGaps
    (assess (shortSequence x) x.dissolvedOrWithdrewNow (shortAmounts x))

def Sequence (x : LaterYear) (v : Outcome ShortAssessment) :=
  Supported (validLengths x) lengthGaps
    (Determination (Continuing x) x.dissolvedOrWithdrewNow (ShortCosts x) v) v

theorem annual_short (x : LaterYear) (v : Outcome ShortAssessment) :
    shortYear x = v ↔ Sequence x v :=
  supported Iff.rfl (determines (stops_after_first_full x) Iff.rfl (short_income_limit x) v)

def repeated := rule Sequence shortYear annual_short
  ⟨⟨⟨2025,1,1⟩,true,true,false⟩,⟨12,12⟩,[],⟨3,3⟩,100,150,0,false⟩

theorem repeated_then_closed :
    let x : LaterYear := ⟨⟨⟨1971,5,3⟩,true,true,false⟩,⟨8,8⟩,[⟨12,8⟩],⟨12,12⟩,30,5,10,false⟩
    shortYear x = .ordinary ⟨30,30,0,.leaveShortRegimeAndUseSection23222SecondThirdYears⟩ ∧
    shortYear {x with dissolvedOrWithdrewNow := true} = .special ⟨30,10,0,.noSubsequentYear⟩ ∧
    shortYear {x with completedPeriodsFromSecond := [⟨12,12⟩]} = .outside ∧
    shortYear {x with completedPeriodsFromSecond := [⟨12,12⟩,⟨12,8⟩], current := ⟨12,9⟩} =
      .ordinary ⟨30,10,0,.continueAdvancingFromLastShort⟩ ∧
    shortYear {x with firstPeriod := ⟨12,12⟩, completedPeriodsFromSecond := [], current := ⟨12,4⟩} = .outside ∧
    shortYear {x with completedPeriodsFromSecond := [⟨12,9⟩,⟨12,12⟩], current := ⟨12,9⟩} = .outside := by decide +kernel

end Commencing
end TaxLaw.CheckCorporate
