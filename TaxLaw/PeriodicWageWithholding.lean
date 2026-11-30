import TaxLaw.PayrollRates2025

namespace TaxLaw.BusinessCreditsLaw
open Lean

/-- All wage and tax calculations in this module take cents. Form
    allowances at steps 3, 4(a), 4(b) are annual whole dollars.
    Step 4(c) and the California supplement are cents per payday. -/
structure WageW4 where
  status : PayStatus := .single
  checkedStep2 : Bool := false
  credits : Nat := 0
  otherIncome : Nat := 0
  deductions : Nat := 0
  extraCents : Nat := 0
  earlierAllowances : Option Nat := none
  nraAmountRequired : Bool := false
  /-- Valid certificate in force declaring both years' tax liability. -/
  noTaxLastAndThisYear : Bool := false
  deriving DecidableEq, Repr, ToJson, FromJson

structure WageDE4 where
  status : PayStatus := .single
  regular : Nat := 0
  estimated : Nat := 0
  extraCents : Nat := 0
  validExemption : Bool := false
  annualize : Bool := false
  deriving DecidableEq, Repr, ToJson, FromJson

def coherentW4 (w : WageW4) :=
  (!w.nraAmountRequired || (w.status == .single && !w.noTaxLastAndThisYear)) &&
    (w.earlierAllowances.isNone || (w.status != .household && !w.checkedStep2 &&
      w.credits+w.otherIncome+w.deductions == 0))

def nearestPay (n d : Nat) := (n + d/2)/d

def payrollPercent (cents bps : Nat) := nearestPay (cents*bps) 10000

/-- Publication 15-T, pp. 6–7. Apply only to withholding, after
    checking the exception for students and business apprentices. -/
def nraPayAmount (period : PayPeriod) (old : Bool) :=
  match period with
  | .annual => if old then 1070000 else 1500000
  | .semiAnnual => if old then 535000 else 750000
  | .quarterly => if old then 267500 else 375000
  | .monthly => if old then 89170 else 125000
  | .semiMonthly => if old then 44580 else 62500
  | .biweekly => if old then 41150 else 57690
  | .weekly => if old then 20580 else 28850
  | .daily => if old then 4120 else 5770

-- Federal lower endpoints are inclusive. California's "over" is
-- strict. Keep the scale factor through period averaging.
def wageRateAmount (us : Bool) (n units : Nat) (bands : List PayBand) :=
  let initial : PayBand := ⟨0,0,0⟩
  let b := bands.foldl (fun earlier band =>
    let cut := band.lowerDollars * 100 * units
    if cut < n || (us && cut == n) then band else earlier) initial
  b.carriedCents*units*10000 + b.rateBps*(n-b.lowerDollars*100*units)

def federalPayAdjust (w : WageW4) :=
  match w.earlierAllowances with
  | some n => 4300*n
  | none => w.deductions + if w.checkedStep2 then 0 else if w.status == PayStatus.married then 12900 else 8600

/-- Worksheet 1A. The aggregate is in cents over "units" periods.
    Skipped periods affect the average. Voluntary dollars are added
    on actual paydays only. Round the target tax to the nearest cent. -/
def federalPayTotal (p : PayPeriod) (w : WageW4) (units aggregate : Nat) :=
  if w.noTaxLastAndThisYear then 0 else
  let n := annualPeriods p
  let foreign := if w.nraAmountRequired then nraPayAmount p w.earlierAllowances.isSome else 0
  let adjusted := (aggregate+foreign*units)*n + units*100*w.otherIncome - units*100*federalPayAdjust w
  let gross := wageRateAmount true adjusted units (annualPaySchedule w.status w.checkedStep2)
  nearestPay (gross-10000*units*100*w.credits) (n*10000)

/-- Publication 15-T (2025), wage-bracket tables §§2–3. Each pair
    gives the exclusive upper endpoint of a run and its row width
    in dollars. The first run is one row starting at zero. -/
def wageBracketWidths (p : PayPeriod) (w : WageW4) : List (Nat × Nat) :=
  if w.earlierAllowances.isNone then
    match p with
    | .weekly => [(145,145),(1925,10)]
    | .biweekly => [(290,290),(520,10),(1225,15),(2285,20),(3755,30)]
    | .semiMonthly => [(315,315),(565,10),(1330,15),(2470,20),(4010,35)]
    | .monthly => [(630,630),(1130,20),(2660,30),(4940,40),(8020,70)]
    | .daily => [(30,30),(395,5)]
    | _ => []
  else
    match p, w.status with
    | .weekly, .married => [(330,330),(790,10),(1930,15)]
    | .weekly, .single => [(125,125),(355,10),(1930,15)]
    | .biweekly, .married => [(660,660),(1580,10),(3680,50)]
    | .biweekly, .single => [(250,250),(700,10),(2110,30),(3760,50)]
    | .semiMonthly, .married => [(715,715),(1715,10),(3915,50)]
    | .semiMonthly, .single => [(270,270),(760,10),(2310,50),(4190,40)]
    | .monthly, .married => [(1430,1430),(3430,40),(8350,60)]
    | .monthly, .single => [(535,535),(1555,30),(4615,60),(8215,80)]
    | .daily, .married => [(70,70),(435,5)]
    | .daily, .single => [(25,25),(400,5)]
    | _, _ => []

def wageMidpoint (pay start : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (stop,width)::rest =>
      if pay < 100*stop then
        let delta := 100*width
        some (start + (pay-start)/delta*delta + delta/2)
      else wageMidpoint pay (100*stop) rest

/-- Worksheets 2 and 3. At each midpoint compute the printed
    tentative tax, rounded to dimes on daily pay and dollars on
    longer periods. Apply step 3 to that tentative tax. -/
def manualWageTax (p : PayPeriod) (w : WageW4) (pay : Nat) : Option Nat := do
  guard (coherentW4 w && w.earlierAllowances.all (· ≤ 10))
  if w.noTaxLastAndThisYear then return 0
  let n := annualPeriods p
  let foreign := if w.nraAmountRequired then nraPayAmount p w.earlierAllowances.isSome else 0
  let earnings := ((pay+foreign)*n+100*w.otherIncome-100*w.deductions)/n
  let mid ← wageMidpoint earnings 0 (wageBracketWidths p w)
  let adjusted := n*mid-100*federalPayAdjust {w with deductions := 0}
  let raw := wageRateAmount true adjusted 1 (annualPaySchedule w.status w.checkedStep2)
  let unit := if p == .daily then 10 else 100
  let tentative := unit*nearestPay raw (unit*n*10000)
  return nearestPay (tentative*n-100*w.credits) n + w.extraCents

structure PeriodHistory where
  earlierPeriods : Nat
  earlierWageCents : Nat
  earlierWithheldCents : Nat
  sameFrequencyAndRequestAccepted : Bool
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PayrollMethod where
  | ordinary
  | manualBracket
  | cumulative (history : PeriodHistory)
  | partYear (history : PeriodHistory) (unemployedDays periodDays expectedTotalDays : Nat)
      (continuousTermCalendarYearAndSignedRequest : Bool)
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Alternative methods use the paid periods in the year or the
    current continuous term. Under Reg. 31.3402(h)(4)-1(b)(2)
    discard a fractional unemployment period. -/
def payrollAveraging (m : PayrollMethod) : Option (PeriodHistory × Nat) := do
  match m with
  | .ordinary | .manualBracket => return (⟨0,0,0,true⟩,0)
  | .cumulative s =>
    guard s.sameFrequencyAndRequestAccepted
    return (s,0)
  | .partYear s gap length expected signed =>
    guard (s.sameFrequencyAndRequestAccepted && signed && length > 0 && length ≤ 365 &&
      expected > 0 && expected ≤ 245 && gap+expected ≤ 365)
    return (s,gap/length)

def periodUS (p : PayPeriod) (w : WageW4) (m : PayrollMethod) (pay : Nat) : Option Nat := do
  guard (coherentW4 w)
  if m == .manualBracket then
    if let some amount := manualWageTax p w pay then return amount
    -- Outside the published table use the automated percentage method.
  let (old,gaps) ← payrollAveraging m
  guard (old.earlierPeriods > 0 || old.earlierWageCents+old.earlierWithheldCents == 0)
  if w.noTaxLastAndThisYear then return 0
  let paid := old.earlierPeriods+1
  let total := federalPayTotal p w (paid+gaps) (old.earlierWageCents+pay)
  return total + paid*w.extraCents - old.earlierWithheldCents

/-- DE 44 tables 1–4. Through ten allowances, divide the accumulated
    annual value. Above ten, use the printed one-allowance value. -/
def caAllowance (value number periods : Nat) :=
  if number ≤ 10 then nearestPay (number*value) periods else number*nearestPay value periods

def periodCA (period : PayPeriod) (w : WageDE4) (pay : Nat) :=
  if w.validExemption then 0 else
  let p := if w.annualize then PayPeriod.annual else period
  let units := if w.annualize then annualPeriods period else 1
  let periods := annualPeriods p
  let doubled := w.status == .household || (w.status == .married && w.regular ≥ 2)
  let scale := if doubled then 2 else 1
  let exemption := 100*nearestPay (18368*scale) periods
  let standard := 100*nearestPay (5540*scale) periods
  let estimates := 100*caAllowance 1000 w.estimated periods
  let credit := caAllowance 16390 w.regular periods
  let income := if pay*units ≤ exemption then 0 else pay*units-standard-estimates
  let gross := nearestPay (wageRateAmount false income 1 (statePaySchedule p w.status)) 10000
  nearestPay (gross-credit) units + w.extraCents

theorem edd_method_b_examples :
    periodCA .weekly {regular := 1} 21000 = 0 ∧
    periodCA .biweekly {status := .married,regular := 2,estimated := 1} 160000 = 328 ∧
    periodCA .monthly {status := .married,regular := 5} 510000 = 389 ∧
    periodCA .weekly {status := .household,regular := 3} 95000 = 220 ∧
    periodCA .semiMonthly {status := .married,regular := 4,annualize := true} 240000 = 547 ∧
    periodCA .monthly {status := .married,regular := 4,annualize := true} 475000 = 983 := by decide +kernel

def januaryStart : PeriodHistory := ⟨0,0,0,true⟩
theorem part_year_boundary :
    periodUS .weekly {} (.partYear januaryStart 120 7 245 true) 200000 = some 0 ∧
    periodUS .weekly {extraCents := 2600} (.partYear januaryStart 119 7 245 true) 200000 = some 2600 ∧
    periodUS .weekly {} (.partYear januaryStart 119 7 246 true) 200000 = none ∧
    periodUS .weekly {} (.cumulative ⟨1,60000,20000,true⟩) 60000 = some 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
