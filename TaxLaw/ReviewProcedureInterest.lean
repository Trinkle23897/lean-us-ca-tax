import TaxLaw.ReviewProcedureCommon
import TaxLaw.FuelRefundInterest
import TaxLaw.SecurityInPlaceOfLien
import TaxLaw.InvalidDistrictPurchases
import TaxLaw.DeficiencyOffsets

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw
open California (Date)

-- The annual rate and the method of compounding are separate issues.
-- RTC §11555 (Part 7) names the §19521 rate. Part 7 is outside
-- §19521(b)'s enumerated parts. Report the consequence of incorporating
-- just the rate versus incorporating the computation method as well.
def railMethods (q : PrivateCarOverpayment) : Option (Nat × Nat) := do
  let (first,stop) ← agreedRailDates q
  let periods ← adjustedRefundSpans q.taxpayer first stop
  let den := 365 * 366 * 10000
  let accrued := (periods.map fun p => p.days * p.annualBP * (if p.leap then 365 else 366)).sum
  let amount := q.amountIllegallyCollected
  return ((amount * accrued + den/2) / den, Reciprocal.interestCents amount periods)

def railTerms (q : PrivateCarOverpayment) : Findings :=
  match railMethods q with
  | none => [showIf true (.missing "Agree both date provisions and supply published rates covering the period.")]
  | some (simple,compound) =>
    [showIf true (.units "§19521 adjusted annual rate with simple accrual, cents" simple),
     showIf true (.units "same annual rates compounded daily, cents" compound),
     showIf (simple == compound) (.cents simple),
     showIf (simple != compound)
       (.conflict "Section 11555 refers to the rate. Section 19521(b) refers to incorporation of the computation method. The two amounts differ.")]

def railRule := ReviewEvidence.rule railTerms railExample

set_option maxRecDepth 30000 in
theorem same_rates_different_methods :
    railMethods railExample = some (197,198) ∧
    railMethods {railExample with amountIllegallyCollected := 1000} = some (8,8) ∧
    railMethods {railExample with selectedByBoard := ⟨2025,5,30⟩} = none := by decide +kernel

def securityAccrual (q : OwnerSecurityReview) : Option Nat := do
  let receipt ← q.depositReceived
  let review ← q.reviewRequested
  let through := q.depositRefunded.getD q.today
  guard (q.security.substitute == .deposit && ownerAppealTimely q && q.reviewedValue.isSome &&
    q.today.valid && receipt.valid && through.valid && q.releaseIssued.any (fun d => receipt.stamp ≤ d.stamp) &&
    review.stamp ≤ through.stamp && through.stamp ≤ q.today.stamp)
  adjustedRefundInterest q.account (opinionExcess q) receipt through

def reviewRefund (q : OwnerSecurityReview) : Findings :=
  let requested := ownerAppealTimely q && q.today.valid && q.reviewRequested.any (fun d => d.stamp ≤ q.today.stamp)
  let deposit := q.security.substitute == .deposit
  let excess := opinionExcess q
  let accrue := requested && excess > 0 && deposit
  [showIf true (.finding "Owner requested timely valuation review" requested),
   showIf (requested && q.reviewedValue.isNone) (.missing "Independent review valuation."),
   showIf (requested && q.reviewedValue.isSome) (.units "excess after prior agency relief, cents" excess),
   showIf (requested && excess > 0 && !deposit) (.duty "Release the bond to the extent of the excess."),
   showIf accrue (.duty "Refund the excess deposit with overpayment interest from receipt to refund."),
   showIf accrue (match securityAccrual q with
     | some n => if q.depositRefunded.isSome then .cents n else .units "interest through observation date only, cents" n
     | none => .missing "Ordered receipt, review and refund dates and applicable overpayment rates."),
   showIf (accrue && q.depositRefunded.isNone) (.missing "Actual payment date to fix final interest.")]

def paidSecurity := {depositedSecurity with depositRefunded := some depositedSecurity.today}
def refundRule := ReviewEvidence.rule reviewRefund paidSecurity

set_option maxRecDepth 30000 in
theorem review_refund_and_observation :
    reliefByAgencyValue paidSecurity = 2000 ∧ opinionExcess paidSecurity = 1000 ∧
    securityAccrual paidSecurity = some 16 ∧ securityAccrual depositedSecurity = some 16 ∧
    securityAccrual {paidSecurity with depositRefunded := some ⟨2025,6,1⟩} = none := by decide +kernel

-- CDTFA's Interest Rates table applies a monthly factor to each month
-- or fraction. Use exact annual basis points divided by twelve.
def cdtfaCreditBP (obs : Observations) (day : Date) : Option Nat := do
  guard day.valid
  let published := if day.stamp < 20240101 || day.stamp > 20270630 then none
    else some (if day.stamp < 20250701 then 500 else 400)
  agreedValues published ((obs.auctions.filter (suitableAuction day)).map fun a =>
    Insurers.refundBP a.bondEquivalent13WeekBP)

def creditCycleBP (t : InterestOnExcess) (m : ChargeMonth) : Option Nat := do
  if let some w := t.agreedWaiver then
    guard (w.first.valid && w.through.valid && w.first.stamp ≤ w.through.stamp)
    if w.first.stamp ≤ m.first.stamp && w.through.stamp ≥ m.through.stamp then return 0
    guard (w.through.stamp < m.first.stamp || m.through.stamp < w.first.stamp)
  let first ← cdtfaCreditBP t.observations m.first
  let last ← cdtfaCreditBP t.observations m.through
  guard (first == last)
  return first

def refundTotalInterest (src : String) (t : InterestOnExcess) : Option Nat := do
  let months ← calendarForCredit src t
  let imposed := restoredInterest src t
  if deniedNewInterest src t then return imposed
  let rates ← (billingMonths months.monthEnd months.beforeAccrual months.through).mapM (creditCycleBP t)
  return imposed + Insurers.simpleCents t.overpaidCents false rates

-- Monthly oil fee in the absence of a different §46152 period,
-- an extension or a payment-day holiday.
def monthlyOilOffset (q : CrossPeriodBalance) : Option OffsetResult := do
  guard (permitsOffset q && ElectronicExcise.monthEnd q.other.overpaidOn == q.other.periodEnding &&
    ElectronicExcise.monthEnd q.current.periodEnding == q.current.periodEnding)
  let nominal := Procedure.following q.current.periodEnding 25
  let due ← Returns.following nominal []
  let debit ← assessedInterest "46253" {q.current with paymentDue := due}
  let credit ← refundTotalInterest "46506" {q.other with settlement := .credit q.current.paid}
  return postedOffset (q.current.liabilityExcludingPenaltiesCents + q.assessedPenaltiesCents + debit)
    (q.other.overpaidCents + credit) (q.electedAmountCents.getD 0)

def oilOffsetEvidence (q : CrossPeriodBalance) : Findings :=
  match monthlyOilOffset q with
  | none => [showIf true (.missing "Different eligible monthly periods, chargeable months, rates and any waiver.")]
  | some x =>
    [showIf true (.reference "Ordinary §46151 monthly payment due on the 25th, adjusted for the weekend. Supply a separate calculation if a holiday or special period applies."),
     showIf true (.units "liability, penalties and debit interest, cents" x.dueCents),
     showIf true (.units "overpayment, restored interest and credit interest, cents" x.availableCents),
     showIf true (.units "maximum permitted discretionary offset, cents" x.limitCents),
     showIf q.electedAmountCents.isSome (.units "applied, cents" x.appliedCents),
     showIf q.electedAmountCents.isSome (.units "balance after election, cents" (Int.ofNat (x.dueCents-x.appliedCents)))]

def oilOffsetRule := ReviewEvidence.rule oilOffsetEvidence comparativeOffset
set_option maxRecDepth 30000 in
theorem offset_and_denied_interest :
    monthlyOilOffset comparativeOffset = some ⟨122080,142200,122080,122080⟩ ∧
    (monthlyOilOffset {comparativeOffset with
      other := {creditExample with agencyFoundCareless := true}}).map (·.availableCents) = some 120080 ∧
    (monthlyOilOffset {comparativeOffset with electedAmountCents := some 300}).map (·.appliedCents) = some 300 := by
  decide +kernel

def districtRefundInterest (q : ImpoundClaim) : Option Nat := do
  guard (invalidTaxRefundDue q)
  let paid ← q.overpayments
  guard ((paid.map InterestOnExcess.overpaidCents).sum == documentedLevyCents q)
  guard (paid.all (fun t => t.overpaidOn.valid && t.overpaidOn.stamp ≤ q.filedOn.stamp &&
    match t.settlement with
    | .refund approval _ filed _ => filed == some q.filedOn && approval.all (fun d => q.filedOn.stamp ≤ d.stamp)
    | .credit _ => false))
  let amounts ← paid.mapM (refundTotalInterest "6907")
  return amounts.sum

def districtEvidence (q : ImpoundClaim) : Findings :=
  let allowed := invalidTaxRefundDue q
  [showIf true (.finding "Invalid district tax refund supported by purchase proof and a timely claim" allowed),
   showIf allowed (.units "documented principal, cents" (documentedLevyCents q)),
   showIf allowed (match districtRefundInterest q with
     | some n => .units "new and previously imposed interest, cents" n
     | none => .missing "Reconcile dated payments to documented levy, refund events, waiver dates and half-year rates.")]

def districtPayment : InterestOnExcess :=
  ⟨3750,0,false,⟨2024,11,15⟩,⟨2024,11,30⟩,31,
    .refund (some ⟨2026,1,2⟩) none (some purchaseClaim.filedOn) false,
    false,false,none,none,ordinaryObservations⟩
def districtPaid := {purchaseClaim with overpayments := some [districtPayment]}
def districtRule := ReviewEvidence.rule districtEvidence districtPaid

set_option maxRecDepth 30000 in
theorem district_payment_reconciliation :
    districtRefundInterest purchaseClaim = none ∧ districtRefundInterest districtPaid = some 209 ∧
    districtRefundInterest {purchaseClaim with overpayments := some [{districtPayment with overpaidCents := 3749}]} = none ∧
    districtRefundInterest {purchaseClaim with
      overpayments := some [{districtPayment with agencyFoundIntentional := true, previouslyChargedInterestCents := 20}]} =
      some 20 := by decide +kernel
end TaxLaw.ReviewProcedure
