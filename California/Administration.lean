import California.Rates
import California.Year

/-! Ordinary procedural tests. Dates, rounded notices, extensions, disabled
    status and coverage exemptions are facts, never inferred from tax amount. -/
namespace California.Admin
open Lean TaxCode.Individual

/-- Form 540 and FTB 3853 filing threshold charts. On a separate married
    return the chart requires combined spouse figures and ages. -/
-- RTC 18501
def filingThresholds (status : Filing) (seniors dependents : Nat)
    (dependentStandard : Option Nat) : Option (Nat × Nat) :=
  if let some x := dependentStandard then some (x,x) else
  let married := status == .mfs || status == .mfj
  if (status == .qss && dependents == 0) || seniors > (if married then 2 else 1) then none
  else
    let gross := if married then 45887 else 22941
    let adjusted := if married then 36711 else 18353
    let first := if seniors > 0 then 11875 else 15833
    let second := if seniors > 0 then 9500 else 11875
    let increase := 7650*seniors + (if dependents > 0 then first else 0) +
      (if dependents > 1 then second else 0)
    some (gross+increase, adjusted+increase)

-- RTC 18501
def filingTest (thresholds : Nat × Nat) (gross agi : Int) (otherRequirement : Bool) :=
  otherRequirement || gross > thresholds.1 || agi > thresholds.2

/-- Short-gap exemption after identifying continuous gaps across calendar
    boundaries. Faces a strict distinction between three and four months. -/
-- RTC 61020
def shortGap (firstShortGap : Bool) (continuousMonths : Nat) :=
  firstShortGap && 0 < continuousMonths && continuousMonths ≤ 3

structure Uncovered where
  adults : Nat
  children : Nat
  deriving ToJson, FromJson, Repr

def bronzeCap (months : List Uncovered) :=
  377 * (months.map (fun m => min 5 (m.adults+m.children))).sum

/-- FTB 3853 steps 1–5, Worksheets A and B. One entry per month, after
    all coverage determinations and exemptions. Input is household income
    after the dependent/spouse calculations. Output is whole dollars. -/
-- RTC 61010 61015 61020
def mandatePenalty (income grossThreshold : Nat) (months : List Uncovered) : Option Nat :=
  if months.length != 12 then none
  else if income ≤ grossThreshold then some 0
  else
    let incomeShare := ((income - grossThreshold) + 20) / 40
    let each := months.map fun m =>
      if m.adults+m.children = 0 then 0 else
      max incomeShare (min 2850 (950*m.adults + 475*m.children))
    some (min (bronzeCap months) ((each.sum+6)/12))

theorem premium_caps (income threshold fee : Nat) (months : List Uncovered)
    (h : mandatePenalty income threshold months = some fee) : fee ≤ bronzeCap months := by
  unfold mandatePenalty at h
  split at h
  · contradiction
  split at h <;> simp only [Option.some.injEq] at h <;> omega

theorem mandate_examples :
    mandatePenalty 80000 61720 (List.replicate 12 ⟨2,1⟩) = some 2375 ∧
    mandatePenalty 1000000 22941 (List.replicate 12 ⟨1,0⟩) = some 4524 ∧
    mandatePenalty 1000000 22941 (List.replicate 12 ⟨0,0⟩) = some 0 := by decide +kernel

/-- Regular annual safe harbor before estimated payments or withholding.
    Prior return eligibility requires a qualifying 12-month year. No farmers,
    fishermen, special installment waiver or annualized income method. -/
-- RTC 19136 19136.3
def requiredAnnual (mfs : Bool) (tax caAGI : Int) (priorTaxAGI : Option (Int × Int)) :=
  let current := percent (pos tax) 90
  let high := if mfs then 500000 else 1000000
  match priorTaxAGI with
  | none => current
  | some (prior, agi) =>
    let priorRate := if agi > (if mfs then 75000 else 150000) then 110 else 100
    if caAGI ≥ high then current else min current (percent (pos prior) priorRate)

-- RTC 19136
def estimateNeeded (mfs : Bool) (tax withheld required : Int) :=
  tax - withheld ≥ (if mfs then 250 else 500) && withheld < required

/-- Cumulative 30/70/70/100% deadlines in the normal 2025 method. -/
-- RTC 19136.1
def installmentTargets (annual : Int) : Int × Int × Int × Int :=
  (percent annual 30, percent annual 70, percent annual 70, annual)

theorem high_income_safe_harbor (tax agi : Int) (mfs : Bool) (prior : Option (Int × Int))
    (high : agi ≥ if mfs then 500000 else 1000000) :
    requiredAnnual mfs tax agi prior = percent (pos tax) 90 := by
  cases prior with
  | none => rfl
  | some pair => cases pair; simp [requiredAnnual, high]

/-- Mandatory-payment status after the triggering payment or original
    return. Separate agency waiver, penalty abatement and exception tests. -/
-- RTC 19011.5
def electronicRequired (previous : Bool) (estimateOrExtension originalLiability : Nat) :=
  previous || estimateOrExtension > 20000 || originalLiability > 80000

/-- Ordinary, non-fraud penalty. 'months' counts commenced months;
    'floorApplies' includes the return type and more-than-60-days tests. -/
-- RTC 19131
def lateFileCents (unpaid months : Nat) (floorApplies : Bool) :=
  max (ppm unpaid (50000 * min 5 months)) (if floorApplies then min 13500 unpaid else 0)

/-- Gross statutory penalty before coordination, relief and offsets.
    Pass each additional monthly outstanding balance, including partial months. -/
-- RTC 19132
def latePayCents (initial : Nat) (balances : List Nat) :=
  min (ppm initial 250000)
    (((10*initial + (balances.take 40).sum) * 5000 + 500000)/1000000)

theorem late_pay_limited (x : Nat) (balances : List Nat) :
    latePayCents x balances ≤ ppm x 250000 := by unfold latePayCents; omega

/-- The later of the two applicable four-year periods and one year from
    overpayment. The filing anniversary is absent unless the return was
    filed on time including extensions. Exceptions are assessed separately. -/
-- RTC 19306
def ordinaryIncomeRefund (duePlus4 : Nat) (timelyFiledPlus4 : Option Nat) (paidPlus1 : Nat) :=
  max (max duePlus4 (timelyFiledPlus4.getD 0)) paidPlus1

-- RTC 19853@RTC19853.20232771
def employerCreditNotice (firstOffsetDays : Int) (firstYear secondYear secondMonth : Nat) :=
  decide (2024 ≤ firstYear ∧ firstYear < 2029 ∧ -7 ≤ firstOffsetDays ∧ firstOffsetDays ≤ 7 ∧
    firstYear = secondYear ∧ secondMonth = 3)

/-- 2025–26 State Controller program. Full income, property, occupancy
    and timing tests still apply. Filing and funds availability are separate. -/
-- RTC 20505 20583 20585
def postponement (ownerOccupant blindOrDisabled reverseMortgage : Bool)
    (age income2024 equity value : Nat) :=
  ownerOccupant && !reverseMortgage && (age ≥ 62 || blindOrDisabled) &&
    income2024 ≤ 55181 && value > 0 && equity ≤ value && 5*equity ≥ 2*value

/-- Different, optional county program. Age test is supplied based on
    full Social Security eligibility or the retroactive rule. -/
-- RTC 20802 20808
def countyDeferral (participatingOwner ageOrDisabilityMet : Bool) (income equity value : Nat) :=
  participatingOwner && ageOrDisabilityMet && income ≤ 35500 &&
    value > 0 && equity ≤ value && 5*equity ≥ value

-- RTC 21018
def feeReimbursementDates (errorDate receiptDate : Nat) := (errorDate + 90, receiptDate + 30)

-- RTC 55081 55082 55083
def petition (daysAfterService : Nat) (written specific oralRequested : Bool) : Bool × Bool :=
  let timely := daysAfterService ≤ 30 && written && specific
  (timely, timely && oralRequested)

/-- Signed Form 540 balance before any elective allocation of overpayment.
    'netTax' already includes refundable income credits. -/
def balance (netTax : Int) (useTax mandate withholding estimated otherPaid : Nat) :=
  netTax + useTax + mandate - withholding - estimated - otherPaid

end California.Admin
