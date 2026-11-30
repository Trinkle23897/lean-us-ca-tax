import TaxLaw.ParachuteShareholderApproval
import TaxLaw.IssueDiscount

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Full calendar-month columns from Table 1 of Revenue Rulings
-- 2025-1,5,6,8,10,12,13,14,17,19,21,24.
-- 120% AFR, semiannual column, in basis points.
def rates280G : List (Nat × Nat × Nat) :=
  [(514,504,538),(515,536,576),(511,529,571),(494,500,547),(481,487,548),(475,484,565),
   (490,498,581),(479,482,571),(475,480,572),(452,460,562),(439,455,548),(436,450,540)]
def measuredRate280G (atDate rateDate dueWithoutChange : Date) : Option Nat := do
  guard (rateDate.year == 2025 && rateDate.valid)
  let (short,mid,long) ← rates280G[rateDate.month-1]?
  return if dueWithoutChange.stamp ≤ (ISO.afterMonths atDate 36).stamp then short
    else if dueWithoutChange.stamp ≤ (ISO.afterMonths atDate 108).stamp then mid else long
structure DiscountBasis where
  -- Joint election in the contract uses its date's rate.
  electedContractDate : Option Date := none
  verifiedRateOtherYearBP : Option Nat := none
  -- A nonintegral compounding period requires a separately
  -- supported discount factor using this rate and these dates.
  irregularFactor : Option Markets.Fraction := none
  deriving Repr, FromJson, ToJson
def discountRate280G (basis : DiscountBasis) (onDay due : Date) :=
  let rateDate := basis.electedContractDate.getD onDay
  if rateDate.year == 2025 then measuredRate280G onDay rateDate due
    else basis.verifiedRateOtherYearBP
def intervalMonths (a b : Date) := (b.year*12+b.month)-(a.year*12+a.month)
-- Entire calendar months after vesting and before scheduled
-- vesting. See Q/A-24(f), examples 3 and 4.
def effectiveFullMonths (a b : Date) :=
  intervalMonths a b - (if a.day == 1 then 0 else 1)
def discount280G (basis : DiscountBasis) (onDay received due : Date) : Option Rat := do
  guard (onDay.valid && received.valid && due.valid && received.stamp ≤ due.stamp &&
    basis.electedContractDate.all (fun d => d.valid && d.stamp ≤ received.stamp))
  if received.stamp ≤ onDay.stamp then return 1
  let rate ← discountRate280G basis onDay due
  let months := intervalMonths onDay received
  if months % 6 == 0 && (ISO.afterMonths onDay months).stamp == received.stamp then
    let n := months/6
    let numerator : Nat := 20000^n
    let denominator : Nat := (20000+rate)^n
    return (numerator:Rat)/denominator
  let f ← basis.irregularFactor
  guard (f.valid && f.owned > 0)
  return (f.owned:Rat)/f.total
theorem short_term_and_half_year :
    let d := (saleToOutside 51).day
    measuredRate280G d d ⟨2028,6,30⟩ = some 475 ∧
    measuredRate280G d d ⟨2028,7,1⟩ = some 484 ∧
    measuredRate280G d d ⟨2034,7,1⟩ = some 565 ∧
    (discount280G {} d ⟨2025,12,30⟩ ⟨2025,12,30⟩).map (· * 102375) = some 100000 ∧
    Markets.onePresent 102375 475 1 = 100000 := by decide +kernel

-- Q/A-34 through 36. Use only years with services, including
-- for predecessors and related entities. Include §911 and
-- citizen/resident equivalents in these income measures.
structure BaseCompensationYear where
  ended : Date
  regularPay : Nat
  noMoreThanAnnual : Nat
  fullPaymentFrequency : Nat
  periodsPaid : Nat
  deriving Repr, FromJson, ToJson
def validBasePayment (t : BaseCompensationYear) :=
  t.ended.valid && t.periodsPaid > 0 && t.periodsPaid ≤ t.fullPaymentFrequency
def annualCompensation (t : BaseCompensationYear) : Rat :=
  (t.regularPay:Rat)*t.fullPaymentFrequency/t.periodsPaid+t.noMoreThanAnnual
inductive BaseHistory where
  | priorYears (periods : List BaseCompensationYear)
  | newHire (noncontingentPreChangeExcludingSecuritiesViolations : BaseCompensationYear)
  deriving Repr, FromJson, ToJson
def annualBase280G (day : Date) : BaseHistory → Option Rat
  | .priorYears ys => do
    let dates := ys.map (·.ended.stamp)
    guard (!ys.isEmpty && ys.length ≤ 5 && dates.eraseDups.length == dates.length &&
      ys.all (fun t => validBasePayment t && t.ended.stamp < day.stamp &&
        civilDay day ≤ civilDay t.ended + 5*371))
    return (ys.map annualCompensation).sum/ys.length
  | .newHire x => do
    guard (validBasePayment x && x.ended.stamp ≤ day.stamp && civilDay day ≤ civilDay x.ended+371)
    return annualCompensation x
def recentFivePeriods (n : Nat) : BaseHistory :=
  .priorYears ([2020,2021,2022,2023,2024].map (fun y => ⟨⟨y,12,31⟩,n,0,12,12⟩))
theorem base_annualizes_only_recurring_pay :
    let t := (saleToOutside 51).day
    annualBase280G t (.priorYears [⟨⟨2024,12,31⟩,40000,20000,12,6⟩]) = some 100000 ∧
    annualBase280G t (.newHire ⟨⟨2025,5,31⟩,20000,10000,12,3⟩) = some 90000 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
