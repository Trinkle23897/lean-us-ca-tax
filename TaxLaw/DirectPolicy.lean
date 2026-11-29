import TaxLaw.ForeignPolicy
namespace TaxLaw.Insurers
open Lean SourceReading
open California (Date)

structure DirectCase where
  quarter : Nat
  placedThisQuarter : List Placement
  contractsPaidThisQuarter : List PaidPolicy
  eligiblePreviouslyTaxedReturnsThisQuarterCents : Nat
  priorAvailableCreditCents : Nat
  prepaymentsCents : Nat
  electRefundOfExcessReturns : Bool
  daysFromLaterOfFilingAndLastFilingDayToRefund : Nat
  timelyPaymentMade : Bool
  unpaidOnDueDateCents : Nat
  unpaidDueToFraud : Bool
  insuredIsPayerBothAndAllBasesEstablished : Bool
  deriving Repr, ToJson, FromJson
def placementDay (d : Nat) := Date.mk (d/10000) (d/100%100) (d%100)
def placementOK (quarter : Nat) (r : Placement) :=
  let d := placementDay r.effectiveOrRenewalYYYYMMDD
  d.valid && d.year == 2025 && (d.month+2)/3 == quarter &&
    r.outOfStateOperationsTaxedByOtherStatesCents ≤ r.outOfStateOperationsCents &&
    r.outOfStateOperationsCents ≤ r.allPremiumCentsPaidOrPayableGroup
def quarterlyDue (quarter : Nat) :=
  if quarter == 4 then Date.mk 2026 3 1 else Date.mk 2025 (3*quarter+3) 1
def three (n : Nat) := (3*n+50)/100
def excessDisposition (excess : Nat) (refund : Bool) :=
  if refund then (0,excess) else (excess,0)
def interestRight (refund daysAfter : Nat) := refund > 0 && daysAfter > 120

structure Excise where
  americanTaxByPaymentCents : List Nat
  usExciseCents : Nat
  caTaxablePremiumsCents : Nat
  caTaxBeforeCreditsCents : Nat
  creditOnReturnsCents : Nat
  caBeforePaymentsCents : Int
  jointTaxBeforePaymentsCents : Int
  returnAndPaymentNominal : Option Date
  excessReturnsCarriedCents : Nat
  excessReturnsRefundCents : Nat
  refundAccruesInterestFromClaim : Bool
  priorCreditAndPaymentsLeftCents : Nat
  caDueBeforePenaltyAndInterestCents : Nat
  caLatePaymentPenaltyCents : Nat
  caFraudPenaltyCents : Nat
  deriving DecidableEq, Repr, ToJson
def directCaseOK (x : DirectCase) :=
  x.insuredIsPayerBothAndAllBasesEstablished && x.quarter ≥ 1 && x.quarter ≤ 4 &&
    x.placedThisQuarter.all (placementOK x.quarter)

def nonadmitted (x : DirectCase) : Except String Excise := do
  if !directCaseOK x then throw "Establish home state, nonadmitted direct procurement, premiums separately paid and payable, prior taxation, US liability, treaty exceptions and single-quarter grouping."
  let us := x.contractsPaidThisQuarter.map foreignExcise
  let base := (x.placedThisQuarter.map directPremium).sum
  let b := three base
  let returned := three x.eligiblePreviouslyTaxedReturnsThisQuarterCents
  let ca := (b:Int)-returned
  let (carry,refund) := excessDisposition (returned-b) x.electRefundOfExcessReturns
  let payments := x.priorAvailableCreditCents+x.prepaymentsCents
  let due := b-returned-payments
  let remaining := payments-(b-returned)
  let nominal := if x.placedThisQuarter.any directPlacement then some (quarterlyDue x.quarter) else none
  if x.unpaidOnDueDateCents > due || (x.timelyPaymentMade != (x.unpaidOnDueDateCents == 0)) then
    throw "Reconcile unpaid balance with quarterly return, prior credits and prepayments."
  return ⟨us,us.sum,base,b,returned,ca,(us.sum:Int)+ca,nominal,carry,refund,
    interestRight refund x.daysFromLaterOfFilingAndLastFilingDayToRefund,remaining,due,
    if x.timelyPaymentMade then 0 else tenth due,
    if x.unpaidDueToFraud then (x.unpaidOnDueDateCents+2)/4 else 0⟩
def directInsurance : Article "CA:13210" := ⟨direct directCaseOK nonadmitted⟩
def quarterlyReturn : Article "CA:13220" :=
  ⟨direct directCaseOK (fun x => (nonadmitted x,"FTB administers; for limitations use cancellation or reduction as overpayment date"))⟩

theorem refund_or_future (amount : Nat) (refund : Bool) :
    let x := excessDisposition amount refund
    (x.1 = 0 ∨ x.2 = 0) ∧ x.1+x.2 = amount ∧
    (interestRight x.2 120 = false ∧ (interestRight x.2 121 = true ↔ refund ∧ amount > 0)) := by
  cases refund <;> simp [excessDisposition,interestRight]

def across (motor := Motor.notInterstate) (broker := false) : DirectCase :=
  let u : PaidPolicy := ⟨.casualty,5000001,true,false,true,false,false,false,false,false,false,false,false,false⟩
  let c : Placement := ⟨20250715,true,true,broker,false,false,10000000,motor,4000000,2500000⟩
  ⟨3,[c],[u],0,0,0,false,0,true,0,false,true⟩
def refund570 (days : Nat) (cash : Bool) : DirectCase :=
  {across .notInterstate with
                  eligiblePreviouslyTaxedReturnsThisQuarterCents := 13000000,
                  daysFromLaterOfFilingAndLastFilingDayToRefund := days,
                  electRefundOfExcessReturns := cash}
end TaxLaw.Insurers
