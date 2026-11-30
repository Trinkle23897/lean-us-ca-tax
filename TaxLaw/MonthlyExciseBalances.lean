import TaxLaw.ExciseModifiedRates
import TaxLaw.ExciseClaimIntervals
import TaxLaw.RefundHearing

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

-- A billing month covers the days AFTER one closing date THROUGH the
-- next. Use the original anchor throughout to avoid short-month drift.
structure ChargeMonth where
  first : Date
  endOfCycle : Date
  through : Date
  deriving Repr, DecidableEq
def billingMonths (monthEnd : Bool) (anchor stop : Date) : List ChargeMonth :=
  let close (offset : Nat) := if monthEnd then Procedure.monthEndAfter anchor offset
                              else Procedure.months anchor offset
  let offsets := List.range (monthNumber stop + 1 - monthNumber anchor)
  offsets.filterMap fun n =>
    let first := California.Statute.plusDays 1 (close n)
    let endDay := close (n+1)
    if stop.stamp < first.stamp then none else some ⟨first,endDay,Procedure.earlier endDay (some stop)⟩
structure InterestWaiver where
  first : Date
  through : Date
  deriving Repr, ToJson, FromJson
def cycleRate (debit includeFractions : Bool) (obs : Observations) (waiver : Option InterestWaiver)
    (m : ChargeMonth) : Option Nat := do
  if let some w := waiver then
    guard (w.first.valid && w.through.valid && w.first.stamp ≤ w.through.stamp)
    if w.first.stamp ≤ m.first.stamp && m.through.stamp ≤ w.through.stamp then return 0
    guard (m.through.stamp < w.first.stamp || w.through.stamp < m.first.stamp)
  guard (includeFractions || m.through == m.endOfCycle)
  let startRate ← modifiedAnnualRate debit obs m.first
  let lastRate ← modifiedAnnualRate debit obs m.through
  -- A cycle that spans two distinct semiannual rates needs an allocation.
  guard (startRate == lastRate)
  return startRate
def chargeByCycle (debit includeFractions monthEnd : Bool) (amount : Nat) (obs : Observations)
    (waiver : Option InterestWaiver) (anchor stop : Date) : Option Nat := do
  guard (anchor.valid && stop.valid)
  if amount == 0 || stop.stamp ≤ anchor.stamp then return 0
  guard (!monthEnd || anchor == ElectronicExcise.monthEnd anchor)
  let periods := billingMonths monthEnd anchor stop
  let rates ← periods.mapM (cycleRate debit includeFractions obs waiver)
  return Insurers.simpleCents amount false rates

structure AssessedBalance where
  liabilityExcludingPenaltiesCents : Nat
  periodEnding : Date
  reportDue : Date
  paymentDue : Date
  telecomDay41051 : Option Date
  paid : Date
  observations : Observations
  deriving Repr, ToJson, FromJson
def assessmentAccrualStart (src : String) (b : AssessedBalance) : Option Date := do
  guard b.periodEnding.valid
  let day ← if ["38412","38423","40072","40083","6482","6513"].contains src then
      some (Procedure.monthEndAfter (Procedure.quarterEnd b.periodEnding) 1)
    else if ["60302","60314","7661","7674","8777","8803"].contains src then
      some (Procedure.monthEndAfter b.periodEnding 1)
    else if ["30202","30223"].contains src then some b.reportDue
    else if src == "41071" || src == "41082" then b.telecomDay41051
    else if src == "32271" then some (California.Statute.plusDays 15 b.periodEnding)
    else if src == "32291" then some (Procedure.following b.periodEnding 15)
    else some b.paymentDue
  guard day.valid
  return day
def assessedInterest (src : String) (b : AssessedBalance) : Option Nat := do
  let day ← assessmentAccrualStart src b
  if day == ElectronicExcise.monthEnd day then
    monthlyAfterDue b.liabilityExcludingPenaltiesCents b.observations day b.paid
  else chargeByCycle true true false b.liabilityExcludingPenaltiesCents b.observations none day b.paid
def deficiencyInterestClauses (src : String) (made : Bool) (b : AssessedBalance) :=
  let start := assessmentAccrualStart src b
  let amount := assessedInterest src b
  [clause made False (Effect.instruction "Exclude penalties. Apply §6591.5 monthly simple interest, including any fraction, through payment."),
   clause (made && start.isSome) False (.deadline (start.getD b.reportDue)),
   clause (made && amount.isSome) False (.cents (amount.getD 0)),
   clause (made && amount.isNone) False (.review "Confirm the statutory starting day, payment, rate observations and any mid-cycle rate change.")]
def exciseBalanceRows (src : String) (b : AssessedBalance) : Plan Effect :=
  ⟨src,[deficiencyInterestClauses src (b.liabilityExcludingPenaltiesCents > 0) b]⟩
def exampleBalance : AssessedBalance :=
  ⟨120000,⟨2025,3,31⟩,⟨2025,4,25⟩,⟨2025,4,30⟩,some ⟨2025,5,31⟩,⟨2025,5,25⟩,ordinaryObservations⟩
theorem partial_month_and_due_day :
    assessedInterest "30202" exampleBalance = some 1100 ∧
    assessedInterest "30202" {exampleBalance with paid := ⟨2025,5,26⟩} = some 2200 ∧
    assessedInterest "41071" exampleBalance = some 0 ∧
    assessedInterest "41071" {exampleBalance with telecomDay41051 := none} = none := by decide +kernel
theorem changed_rates_in_a_cycle :
    chargeByCycle true true false 120000 ordinaryObservations none ⟨2025,6,25⟩ ⟨2025,7,1⟩ = none ∧
    chargeByCycle true true true 120000 ordinaryObservations none ⟨2025,5,31⟩ ⟨2025,7,1⟩ = some 2100 :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
