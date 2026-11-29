import TaxLaw.CompanyChecks
import TaxLaw.Payments
import TaxLaw.SourceReading
import TaxLaw.Home

namespace TaxLaw.Advance
open SourceReading Payments Lean
open California (Date)

-- Tax inputs in whole dollars. Plans and underpayments in cents.
-- A "plan" expresses the regular minimum timely payments for a
-- selected safe harbor, not necessarily the penalty if it is missed.
structure Past where
  fullYearReturnFiled : Bool
  annualLiability : Nat
  predecessorOrOwnTests : List (Nat × Nat)
  deriving Repr, ToJson, FromJson

-- Each pair is income and apportioned §1561 threshold for one of
-- the 3 prior years. Include predecessors. US ignores §172/1212(a)
-- carry-ins and CA ignores NOL deductions. Each side has its own data.
def large (ca : Bool) (s : Past) :=
  s.predecessorOrOwnTests.any fun (base,limit) => base ≥ if ca then 1000000 else limit

def priorAllowed (p : Past) := p.fullYearReturnFiled && p.annualLiability > 0

def previousTest (p : Past) (current minTax : Nat) :=
  if priorAllowed p then min current (max minTax p.annualLiability) else current

def ordinary (ca : Bool) (current minimum : Nat) : Four :=
  if !ca then installments .federal (100*current)
  else
    let m := min current minimum
    let a := max (100*m) (30*current)
    let b := max a (70*current)
    ⟨a,b-a,0,100*current-b⟩

def regularPlan (ca : Bool) (p : Past) (current minimum : Nat) : Four :=
  let now := ordinary ca current minimum
  let other := ordinary ca (previousTest p current minimum) minimum
  if large ca p then
    {now with first := other.first, second := now.second+(now.first-other.first)}
  else other

theorem regular_total (ca : Bool) (total floor : Nat) :
    (ordinary ca total floor).sum = 100*total := by
  cases ca
  · exact conservation .federal (100*total)
  · simp [ordinary,Four.sum]; omega

theorem whole_floor (n m : Nat) (low : n ≤ m) : ordinary true n m = ⟨100*n,0,0,0⟩ := by
  simp [ordinary]; omega

theorem first_lower (ca : Bool) (p : Past) (current floor : Nat) :
    (ordinary ca (previousTest p current floor) floor).first ≤ (ordinary ca current floor).first := by
  have lt : previousTest p current floor ≤ current := by unfold previousTest; split <;> omega
  cases ca <;> simp [ordinary,installments] <;> omega

theorem caught_up (ca : Bool) (p : Past) (current minimum : Nat) (big : large ca p) :
    let t := regularPlan ca p current minimum
    let n := ordinary ca current minimum
    t.first+t.second = n.first+n.second ∧ t.sum = 100*current := by
  have := first_lower ca p current minimum
  have := regular_total ca current minimum
  simp only [regularPlan,big,↓reduceIte,Four.sum] at *; omega

theorem needs_return (ca : Bool) (p : Past) (current floor : Nat) (no : priorAllowed p = false) :
    regularPlan ca p current floor = ordinary ca current floor := by
  simp [regularPlan,previousTest,no]

-- US §6655(b)(3) pays the oldest unpaid first. CA §19145(b)
-- applies a payment ON an installment date to that installment
-- before any old shortfall. Allocation within earlier debts separate.
structure Allocation where
  olderUnpaid : Nat
  thisUnpaid : Nat
  surplus : Nat
  deriving Repr, DecidableEq, ToJson

def route (ca : Bool) (overdue due paid : Nat) : Allocation :=
  if ca then ⟨overdue-(paid-due),due-paid,paid-(overdue+due)⟩
  else ⟨overdue-paid,due-(paid-overdue),paid-(overdue+due)⟩

theorem no_double_use (ca : Bool) (old due paid : Nat) :
    let r := route ca old due paid
    r.olderUnpaid+r.thisUnpaid+paid = old+due+r.surplus := by
  cases ca <;> simp [route] <;> omega

inductive Entity where
  | ordinary | exempt511 | privateFoundation | sCorporation
  deriving DecidableEq

def charity (kind : Entity) := kind == .exempt511 || kind == .privateFoundation
def closingMonth (ca : Bool) (kind : Entity) :=
  if charity kind then 5 else if ca || kind == .sCorporation then 3 else 4

inductive Periods where | standard | first | second
  deriving DecidableEq

def months (ca : Bool) (kind : Entity) (choice : Periods)
    (choiceTimely : Bool) : Option Four :=
  if choice != .standard && !choiceTimely then none
  else match choice with
  | .standard =>
    if !charity kind then some ⟨3,3,6,9⟩
    else if ca then some ⟨2,4,7,10⟩ else some ⟨2,3,6,9⟩
  | .first => some ⟨2,4,7,10⟩
  | .second => if !ca && charity kind then none else some ⟨3,5,8,11⟩

def part (q : Four) (k : Fin 4) := match k.val with
  | 0 => q.first | 1 => q.second | 2 => q.third | _ => q.last

def cumulative (q : Four) (k : Fin 4) := match k.val with
  | 0 => q.first | 1 => q.first+q.second | 2 => q.first+q.second+q.third | _ => q.sum

-- Annualized and seasonal alternatives are *cumulative*. Previously
-- required amounts, not amounts actually paid, determine the next
-- federal installment. An unrecaptured reduction stays outstanding.
def alternative (reg : Four) (k : Fin 4) (alreadyRequired : Nat)
    (taxOnAnnualizedDollars seasonalCents : Option Nat) :=
  let normal := cumulative reg k
  let annual := (taxOnAnnualizedDollars.map (fun tax => 25*(k.val+1)*tax)).getD normal
  min normal (min annual (seasonalCents.getD normal)) - alreadyRequired

theorem recapture (r : Four) (k : Fin 4) (paid : Nat) (h : paid ≤ cumulative r k) :
    alternative r k paid none none + paid = cumulative r k := by
  simp [alternative]; omega

def similarToPartnership (holdingBps topFiveBps : Nat) :=
  holdingBps ≥ 1000 && topFiveBps ≥ 5000

-- Exact average of three matching-period proportions. Restrict
-- each prior year's aggregate to a positive denominator. Tax
-- function supplied after checking all applicable rates and credits.
structure HistoryMonths where
  yearIncome : Nat
  sameMonthsIncome : Int

def average (x y z : HistoryMonths) : Option Rat :=
  if x.yearIncome == 0 || y.yearIncome == 0 || z.yearIncome == 0 then none
  else some (((x.sameMonthsIncome : Rat)/x.yearIncome +
              (y.sameMonthsIncome : Rat)/y.yearIncome +
              (z.sameMonthsIncome : Rat)/z.yearIncome)/3)

structure Seasonal where
  consecutiveSixBase : Rat
  precedingMonthsBase : Rat
  throughFilingMonthBase : Rat
  thisYearBeforeFilingMonth : Rat

def seasonal (taxComputed : Rat → Rat) (s : Seasonal) : Option Rat :=
  if s.consecutiveSixBase * 10 ≥ 7 && s.precedingMonthsBase > 0 then
    some (taxComputed (s.thisYearBeforeFilingMonth/s.precedingMonthsBase)*s.throughFilingMonthBase)
  else none

-- Partial payments split into tranches before this calculation.
-- For 2025 calendar-year requests count (due, paid]. Waiver and
-- any extension must be applied to the inputs first.
def weightedDays (ca : Bool) (a b : Nat) :=
  let cut := Home.ordinal (if ca then Date.mk 2025 6 30 else Date.mk 2026 3 31)
  let old := (min b cut)-a
  let later := b-(max a cut)
  (if ca then 8*old+7*later else 7*old+6*later)

theorem no_day_lost (ca : Bool) (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    weightedDays ca a b + weightedDays ca b c = weightedDays ca a c := by
  cases ca <;> simp only [weightedDays,Bool.false_eq_true,↓reduceIte] <;> omega

structure Tranche where
  amountCents : Nat
  starts : Date
  paid : Option Date
  cutoff : Date

def penaltyNumerator (ca : Bool) (x : Tranche) :=
  let stop := Home.ordinal x.cutoff
  x.amountCents * weightedDays ca (Home.ordinal x.starts) (min stop (Home.ordinal (x.paid.getD x.cutoff)))

def penaltyCents (ca : Bool) (xs : List Tranche) :=
  ((xs.map (penaltyNumerator ca)).sum + 18250)/36500

-- IRC §6425, distinct from a regular refund claim.
structure Quick where
  afterCloseByFourthMonth15BeforeReturnDay : Bool
  validVerifiedFormAllInformationIncludingConsolidatedLimits : Bool
  paid : Nat
  predictedUnder6425c : Nat
  adjustmentAfterExamination : Nat
  materialProblemUncorrectableIn45Days : Bool
  liabilityOffsetAllowed : Nat
  finalUnder6425c : Nat
  releasedBeforeFourthMonth15 : Bool
  deriving Repr, ToJson, FromJson

def request (q : Quick) := q.paid-q.predictedUnder6425c

def canFile (q : Quick) :=
  q.afterCloseByFourthMonth15BeforeReturnDay && q.validVerifiedFormAllInformationIncludingConsolidatedLimits

def sufficient (q : Quick) (adj : Nat) := adj ≥ 500 && 10*adj ≥ q.predictedUnder6425c

def excessive (q : Quick) (adjustment : Nat) :=
  if q.releasedBeforeFourthMonth15 then min adjustment (q.finalUnder6425c - (q.paid - adjustment)) else 0

structure Exam where
  within45DaysLimitedReview : Bool
  mayDisallowForErrors : Bool
  qualifiesByAmount : Bool
  creditIfAllowed : Nat
  refundIfAllowed : Nat
  excessiveIfAllowed : Nat
  deriving Repr, DecidableEq, ToJson

def examine (q : Quick) : Exam :=
  let eligible := canFile q && sufficient q (request q) && sufficient q q.adjustmentAfterExamination
  let approved := if eligible then q.adjustmentAfterExamination else 0
  let offset := min q.liabilityOffsetAllowed approved
  ⟨canFile q,q.materialProblemUncorrectableIn45Days,eligible,offset,approved-offset,excessive q approved⟩

def quickApplication : Article "US:6425" :=
  ⟨direct canFile (fun q => (examine q,
    "Limited review as practicable, credit discretionary, refund remainder within 45 days. Reduce estimates on release except for §6655. Application is not a refund claim."))⟩

theorem no_extra_refund (x : Quick) (a : (examine x).qualifiesByAmount) :
    (examine x).creditIfAllowed + (examine x).refundIfAllowed = x.adjustmentAfterExamination ∧
    (examine x).excessiveIfAllowed ≤ x.adjustmentAfterExamination := by
  simp only [examine] at a ⊢
  simp only [a,↓reduceIte,excessive]; split <;> omega

end TaxLaw.Advance
