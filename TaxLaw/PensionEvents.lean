import TaxLaw.IndividualRules

namespace TaxLaw.Pension
open TaxCode.Individual Lean

/-- IRC §72(d)(1). Current Table 1 and Table 2. For a fixed term
    with no life contingency use the actual number of installments. -/
inductive Duration
  | singleLife
  | jointLives (secondAge : Nat)
  | fixed (count : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson

def payments (age : Nat) : Duration → Nat
  | .singleLife =>
    if age ≤ 55 then 360 else if age ≤ 60 then 310 else if age ≤ 65 then 260
    else if age ≤ 70 then 210 else 160
  | .jointLives other =>
    let years := age+other
    if years ≤ 110 then 410 else if years ≤ 120 then 360 else if years ≤ 130 then 310
    else if years ≤ 140 then 260 else 210
  | .fixed n => n

structure Contract where
  qualified4974c1To3 : Bool
  started : Date
  ageAtStart : Nat
  duration : Duration
  guaranteedMonths : Nat
  investmentAfterAnyPriorDistribution : Nat
  priorExclusions : Nat
  monthsThisYear : Nat
  amountEachMonth : Nat
  deriving Repr, FromJson, ToJson

def simple (x : Contract) : Bool :=
  x.qualified4974c1To3 && x.started.valid && 1998 ≤ x.started.year &&
    (x.ageAtStart < 75 || x.guaranteedMonths < 60) &&
    payments x.ageAtStart x.duration > 0

def receipts (x : Contract) := x.monthsThisYear*x.amountEachMonth
def unrecovered (x : Contract) := x.investmentAfterAnyPriorDistribution-x.priorExclusions

/-- Uniform monthly payments. Round once at the annual return line. -/
def taxFree (x : Contract) :=
  let n := payments x.ageAtStart x.duration
  if n == 0 then 0 else min (unrecovered x) (min (receipts x)
    ((2*x.investmentAfterAnyPriorDistribution*x.monthsThisYear+n)/(2*n)))

structure Recovery where
  included : Nat
  used : Nat
  balance : Nat
  deriving ToJson, DecidableEq, Repr

def recover (income additionalBasis : Nat) : Recovery :=
  ⟨income-additionalBasis,min income additionalBasis,additionalBasis-income⟩

/-- The account custodian must establish the amount outside the five-year
    window including earnings, and the §72 earnings in this transfer. -/
structure School where
  opened : Date
  paid : Date
  unchangedBeneficiaryDirectTransferToOwnRoth : Bool
  outsideFiveYears : Nat
  priorRollovers : Nat
  amount : Nat
  earnings : Nat
  deriving Repr, ToJson, FromJson

def cap (x : School) (annualRoom : Nat) :=
  let d := ISO.afterMonths x.opened 180
  if x.unchangedBeneficiaryDirectTransferToOwnRoth && x.opened.valid &&
    x.paid.valid && d.valid && d.stamp ≤ x.paid.stamp && x.paid.year ≥ 2024
  then min (min x.amount x.outsideFiveYears) (min annualRoom (35000-x.priorRollovers))
  else 0

inductive Transaction
  | pension (contract : Contract) (unrecovered17085Basis : Nat)
  | school (transfer : School) (noOtherIRAsCompensationAdjustmentsOrExceptions : Bool)
  deriving Repr, ToJson, FromJson

structure Result where
  federalPension : Nat := 0
  anticipatedPayments : Nat := 0
  recoveredUS : Nat := 0
  remainingUS : Nat := 0
  recoveredCAExtra : Nat := 0
  remainingCAExtra : Nat := 0
  qtpToRoth : Nat := 0
  caTaxable529 : Nat := 0
  deriving Repr, ToJson, DecidableEq

def settlement (x : Contract) (extra : Nat) : Result :=
  let us := receipts x - taxFree x
  let ca := recover us extra
  {federalPension := us, anticipatedPayments := payments x.ageAtStart x.duration,
   recoveredUS := taxFree x, remainingUS := unrecovered x - taxFree x,
   recoveredCAExtra := ca.used, remainingCAExtra := ca.balance}

def event (h : Household) : Transaction → Except String Result
  | .pension x extra => do
    let year := x.started.year
    let youngest := x.ageAtStart + (2025-year)
    if !simple x || year > 2025 || h.pensions != 0 || h.head.age < 61 ||
      h.head.age < youngest || h.head.age > youngest+1 ||
      x.monthsThisYear == 0 || x.monthsThisYear > 12 ||
      (year == 2025 && (x.monthsThisYear + x.started.month > 13 || x.priorExclusions > 0)) ||
      x.priorExclusions > x.investmentAfterAnyPriorDistribution then
      throw "Use one ordinary equal-payment pension with a documented cost and no early payment"
    if let .fixed n := x.duration then
      if n != x.guaranteedMonths || n < x.monthsThisYear then throw "Review fixed term"
    return settlement x extra
  | .school r confirmed => do
    let limit := min h.wages.toNat (A.iraDollarLimit h.head.age).toNat
    if !confirmed || h.filing != .single || h.iraContributions != 0 || h.seIncome != 0 ||
      !r.paid.valid2025 || r.amount == 0 || r.earnings > r.amount ||
      cap r limit != r.amount then
      throw "Review QTP earnings, dates, same beneficiary, annual and lifetime limits or excess rollover"
    return {qtpToRoth := r.amount, caTaxable529 := r.earnings}

end TaxLaw.Pension
