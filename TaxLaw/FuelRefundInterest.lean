import TaxLaw.OverpaymentInterestPeriods
import TaxLaw.FranchiseOverpaymentInterest
import TaxLaw.PublicTaxWarrants
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure FuelClaimTimes where
  refundCents : Nat
  creditTakenOnReturn : Bool
  receivedBy : Agency
  received : Date
  receivedComplete : Option Date
  approved : Option Date
  paid : Option Date
  today : Date
  pmiaAnnualYield : Option (Date × Nat)
  observations : Observations
  deriving Repr, ToJson, FromJson
def fuelWaitingDay (motor : Bool) (q : FuelClaimTimes) : Option Date := do
  guard (q.receivedBy == (if motor then Agency.controller else .board) &&
         !q.creditTakenOnReturn && q.received.valid && q.refundCents > 0)
  let complete ← q.receivedComplete
  guard (complete.valid && q.received.stamp ≤ complete.stamp)
  let actual ← if motor then q.paid else q.paid <|> some q.today
  guard (actual.valid && complete.stamp ≤ actual.stamp)
  let received := if motor then q.received else complete
  guard ((California.Statute.plusDays 20 received).stamp < actual.stamp)
  return complete
def dieselInterestRange (q : FuelClaimTimes) : Option (Date × Date) := do
  let complete ← fuelWaitingDay false q
  let approved ← q.approved
  guard (approved.valid && complete.stamp ≤ approved.stamp && approved.stamp ≤ (q.paid.getD q.today).stamp)
  return (Procedure.following complete 1,Procedure.following approved 31)
def dieselClaimInterest (q : FuelClaimTimes) : Option Nat := do
  let (first,last) ← dieselInterestRange q
  chargeInterest q.refundCents false false q.observations first last
def motorClaimDays (q : FuelClaimTimes) : Option Nat := do
  let complete ← fuelWaitingDay true q
  let paid ← q.paid
  let first := California.Statute.plusDays 21 complete
  return civilDay paid + 1 - civilDay first
def motorClaimYield (q : FuelClaimTimes) : Option Nat := do
  let complete ← fuelWaitingDay true q
  let (day,rate) ← q.pmiaAnnualYield
  guard (day == California.Statute.plusDays 20 complete)
  return rate
def motorClaimInterest (q : FuelClaimTimes) : Option Nat := do
  let days ← motorClaimDays q
  if days == 0 then return 0
  let rate ← motorClaimYield q
  -- Simple 365-day accrual at the yield fixed on the day before accrual.
  return Insurers.simpleCents q.refundCents true (List.replicate days rate)
def fuelRefundRows (src : String) (q : FuelClaimTimes) : Plan Effect :=
  let motor := src == "8108"
  let complete := fuelWaitingDay motor q
  let first := complete.map fun d =>
    if motor then California.Statute.plusDays 21 d else Procedure.following d 1
  let stop := if motor then q.paid else (dieselInterestRange q).map Prod.snd
  let amount := if motor then motorClaimInterest q else dieselClaimInterest q
  let start := [
    clause complete.isSome False (Effect.instruction (if motor then
         "After 20 days from receipt, use the PMIA yield on day 20 after proper completion. Interest starts on day 21."
      else "After 20 days from receipt of a complete claim, use monthly §6591.5 interest starting the following month.")),
    clause first.isSome False (.deadline (first.getD q.received)),
    clause amount.isSome False (.cents (amount.getD 0)),
    clause (complete.isSome && amount.isNone) False (.review "Confirm approval and the applicable PMIA yield or monthly rates.") ]
  let ending := [
    clause (complete.isSome && stop.isSome) False (Effect.deadline (stop.getD q.received)),
    clause (complete.isSome && motor && (motorClaimYield q).isSome) False (.rate ((motorClaimYield q).getD 0) 1)]
  let noCredit := directRow q.creditTakenOnReturn "No interest on a credit taken on a tax return."
  ⟨src,if motor then [start ++ ending ++ noCredit] else [start,ending,noCredit]⟩
def approvedFuel : FuelClaimTimes :=
  ⟨365000,false,.controller,⟨2025,5,1⟩,some ⟨2025,5,1⟩,some ⟨2025,5,12⟩,some ⟨2025,5,22⟩,
    ⟨2025,5,23⟩,some (⟨2025,5,21⟩,400),ordinaryObservations⟩
theorem twentieth_and_twenty_first_days :
    motorClaimDays {approvedFuel with paid := some ⟨2025,5,21⟩} = none ∧
    motorClaimInterest approvedFuel = some 40 ∧
    dieselClaimInterest {approvedFuel with receivedBy := .board} = some 1521 ∧
    motorClaimDays {approvedFuel with creditTakenOnReturn := true} = none := by decide +kernel

structure PrivateCarOverpayment where
  taxpayer : AccountType
  amountIllegallyCollected : Nat
  paid : Date
  taxDue : Date
  refundWarrantOrCreditAllowance : Date
  selectedByBoard : Date
  settlement : ClaimSettlement
  deriving Repr, ToJson, FromJson
def privateCarIsCredit (q : PrivateCarOverpayment) :=
  match q.settlement with | .credit .. => true | .refund .. => false
def carAwardLimit (q : PrivateCarOverpayment) : Option Date := do
  let day := q.refundWarrantOrCreditAllowance
  guard (day.valid && q.paid.valid && q.paid.stamp ≤ day.stamp)
  if privateCarIsCredit q then return day
  let chosen := q.selectedByBoard
  guard (chosen.valid && q.paid.stamp ≤ chosen.stamp && chosen.stamp < day.stamp &&
         day.stamp ≤ (California.Statute.plusDays 30 chosen).stamp)
  return chosen
def agreedRailDates (q : PrivateCarOverpayment) : Option (Date × Date) := do
  let endDay ← carAwardLimit q
  let statutory ← settlementDates q.settlement
  guard (q.taxDue.valid && q.paid == Procedure.following q.taxDue 1 && endDay == Procedure.endInterest 31 statutory)
  return (q.paid,endDay)
-- §11555 names the adjusted rate. §19521(b) refers to provisions
-- incorporating the method. Resolve an amount automatically when both
-- simple and daily compounded calculations agree to the cent.
def comparableRailInterest (q : PrivateCarOverpayment) : Option Nat := do
  let (first,stop) ← agreedRailDates q
  let periods ← adjustedRefundSpans q.taxpayer first stop
  let denominator := 365 * 366 * 10000
  let numerator := (periods.map fun p =>
      p.days * p.annualBP * (if p.leap then 365 else 366)).sum
  let simple := (q.amountIllegallyCollected*numerator + denominator/2)/denominator
  guard (simple == Reciprocal.interestCents q.amountIllegallyCollected periods)
  return simple
def railRefundRows (src : String) (q : PrivateCarOverpayment) : Plan Effect :=
  let active := q.amountIllegallyCollected > 0
  let credit := privateCarIsCredit q
  let limit := carAwardLimit q
  let stop := (settlementDates q.settlement).map (Procedure.endInterest 31)
  let agree := agreedRailDates q
  let interest := comparableRailInterest q
  let rate := publishedRateBP q.paid (q.taxpayer == .corporation && q.paid.stamp ≥ 20020701)
  let finish (applies : Bool) (text : String) := [
    clause (active && applies) False (Effect.instruction text),
    clause (active && applies && stop.isSome) False (.deadline (stop.getD q.paid))]
  ⟨src,[[
     clause active False (.instruction "Pay §19521 adjusted annual interest on the tax found illegally collected."),
     clause active False (.cents q.amountIllegallyCollected),
     clause (active && q.paid.valid && rate.isSome) False (.rate (rate.getD 0) 1),
     clause (active && q.paid.valid) False (.deadline q.paid),
     clause (active && q.taxDue.valid) False (.deadline (Procedure.following q.taxDue 1)),
     clause (active && limit.isSome) False (.deadline (limit.getD q.paid)),
     clause (active && agree.isNone) False (.review "Reconcile the payment and following-month starts and the credit-allowance or warrant window with the subdivision end date."),
     clause (active && interest.isSome) False (.cents (interest.getD 0)),
     clause (active && agree.isSome && interest.isNone) False (.review "Check intervening adjusted annual rates and whether §19521(b) compounding applies.")],
    finish (!credit) "End of the month following approval or earlier notice inviting an unfiled claim.",
    finish credit "Stop when computation of interest on the offset liability stops."]⟩
def railExample : PrivateCarOverpayment :=
  ⟨.corporation,24000,⟨2025,4,1⟩,⟨2025,3,31⟩,⟨2025,6,30⟩,⟨2025,5,31⟩,
    .refund (some ⟨2025,4,16⟩) none none false⟩
theorem warrant_thirty_day_window :
    agreedRailDates railExample = some (⟨2025,4,1⟩,⟨2025,5,31⟩) ∧
    agreedRailDates {railExample with refundWarrantOrCreditAllowance := ⟨2025,7,1⟩} = none :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
