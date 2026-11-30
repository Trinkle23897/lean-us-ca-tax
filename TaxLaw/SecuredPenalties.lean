import TaxLaw.SecuredPrincipal

namespace TaxLaw.RealtyCollectionsLaw
open Lean California CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure BillNotice where
  taxesDue : Bool
  sent : Date
  lateAmendedOrCorrected : Bool
  paidInFullOn : Option Date
  ownerProvedFailureToSendToRollOrAuthorizedAddressCausedDefault : Bool
  supervisorsAuthorizedAndCollectorEstablishedProcedure : Bool
  purchasedAfterLienDate : Bool
  countyFailedToNotifyAndCausedDelinquency : Bool
  fiscalEndNamedAsAssessee : Nat
  recommendedAndApprovedByResolution : Bool
  deriving Repr,ToJson,FromJson

def daysToPay (n : BillNotice) :=
  n.sent.valid && n.paidInFullOn.any fun d =>
    d.valid && n.sent.stamp ≤ d.stamp && d.stamp ≤ (Statute.plusDays 30 n.sent).stamp
def mayCancelOnAcquisition (n : BillNotice) :=
  n.supervisorsAuthorizedAndCollectorEstablishedProcedure && n.purchasedAfterLienDate &&
    n.countyFailedToNotifyAndCausedDelinquency && n.paidInFullOn.any
      (fun d => d.valid && d.stamp ≤ (Date.mk n.fiscalEndNamedAsAssessee 6 30).stamp)

def reliefRows (n : BillNotice) : List (List Entry) :=
  let cause := n.ownerProvedFailureToSendToRollOrAuthorizedAddressCausedDefault
  let discretion := mayCancelOnAcquisition n
  [[atDate n.taxesDue (Secured.dueDate false),
    requires n.taxesDue "Collector mails or transmits a bill by November 1. Nonreceipt alone leaves the lien and penalties enforceable.",
    requires cause "Cancel delinquency penalties for proven collector address failure.",
    requires n.supervisorsAuthorizedAndCollectorEstablishedProcedure "Consider cancellation under adopted county procedures.",
    requires discretion "A timely paying post-lien-date acquirer may obtain relief by board resolution on recommendation.",
    requires (discretion && n.recommendedAndApprovedByResolution) "Cancel the approved penalty."],
   [requires (n.lateAmendedOrCorrected && daysToPay n) "Cancel the delinquency penalty for full payment within 30 days."],
   [atDate n.sent.valid (Statute.plusDays 30 n.sent),
    requires (daysToPay n) "A taxpayer has at least 30 days to pay free of penalty."]]

def penaltyRow (alternate second : Bool) (q : BillPayment.SecuredBill) : List Entry :=
  let governs := q.localResolutionSplitsPersonal == alternate && q.second == second
  let bill := (BillPayment.installment q).toOption
  let x := bill.getD ⟨none,Secured.dateOfDelinquency second,0,0,0,0,0⟩
  let applies := governs && bill.isSome
  [pending (governs && bill.isNone) "Check delivery, local time, clearing and any relief before assessing delinquency.",
   clause applies False (.closes ⟨x.delinquencyDay,Secured.closing q.localClosing⟩),
   amount applies x.installmentCents,amount applies x.balanceUnpaidPrincipal,
   amount applies (x.chargeCents+x.canceledValue),amount applies x.canceledValue,
   amount applies x.chargeCents]

def lateCalendar (second : Bool) (legalHolidays boardOrderedShortNextDays : List Date)
    (closeMinute : Nat) : List Entry :=
  let initial := Secured.dateOfDelinquency second
  let shift := !Secured.openDay legalHolidays initial
  let closed := legalHolidays ++ if shift then boardOrderedShortNextDays else []
  let adjusted := Secured.adjusted second closed
  let ok := closed.all Date.valid && closeMinute < 1440 && adjusted.isSome
  [pending (!ok) "Obtain the authorized local closing time and a complete calendar.",
   clause ok False (.closes ⟨adjusted.getD initial,Secured.closing closeMinute⟩),
   requires (ok && shift) "Use the next business day. Count the ordered early closures as legal holidays."]

inductive ValuationKind where
  | ownedReal | possessory | crossSecuredPersonal | other
  deriving DecidableEq,Repr,ToJson,FromJson

structure DelinquentNotice where
  secondDelinquent : Bool
  kind : ValuationKind
  appearsBySpecialAssessmentWithoutValue : Bool
  actualCostCents : Nat
  localFeeCents : Nat
  deriving Repr,ToJson,FromJson

def noticeCost (q : DelinquentNotice) :=
  if q.secondDelinquent && q.kind != .other then
    min 5500 (min q.localFeeCents q.actualCostCents) else 0
theorem per_entry_cost_limit (q : DelinquentNotice) :
    noticeCost q ≤ 5500 ∧ noticeCost q ≤ q.actualCostCents ∧ noticeCost q ≤ q.localFeeCents := by
  unfold noticeCost
  split <;> omega
def feeRows (q : DelinquentNotice) : List (List Entry) :=
  let charge := noticeCost q
  let applies := q.secondDelinquent && q.kind != .other
  [[amount applies charge],[amount (applies && q.kind == .ownedReal) charge],
   [amount (applies && q.kind == .possessory) charge],
   [amount (applies && q.kind == .crossSecuredPersonal) charge],
   [requires (applies && q.appearsBySpecialAssessmentWithoutValue)
       "Collect the per-valuation cost even without a stated value."]]

def creditPart (tax charges tender : Nat) :=
  let costsPaid := min tender charges
  let principalPaid := min (tender-costsPaid) tax
  (costsPaid,principalPaid,tax+charges-tender)

theorem partial_payment_order (tax charges tender : Nat) :
    let r := creditPart tax charges tender
    r.1 + r.2.1 + r.2.2 = tax + charges ∧ (r.2.1 > 0 → r.1 = charges) := by
  simp only [creditPart]; omega

def acceptedPart (board collector : Bool) (tax costs tender : Nat) : List Entry :=
  let short := 0 < tender && tender < tax+costs
  let r := creditPart tax costs tender
  [requires (short && board) "Collector may accept the partial payment.",
   clause (short && board && collector) False (.payment r.1 r.2.1 r.2.2)]

inductive DelinquencyQuestion where
  | noticePeriod (q : BillNotice)
  | securedDecember (q : BillPayment.SecuredBill)
  | securedApril (q : BillPayment.SecuredBill)
  | shiftedDay (second : Bool) (holidays earlyClosures : List Date) (close : Nat)
  | ordinaryCost (q : DelinquentNotice)
  | ordinaryPartial (board collector : Bool) (tax costs tender : Nat)
  | electedDecember (q : BillPayment.SecuredBill)
  | electedApril (q : BillPayment.SecuredBill)
  | electedDay (second : Bool) (holidays earlyClosures : List Date) (close : Nat)
  | electedCost (q : DelinquentNotice)
  | electedPartial (board collector : Bool) (tax costs tender : Nat)
  deriving Repr,ToJson,FromJson

def delinquencyPlan : DelinquencyQuestion → Plan Effect
  | .noticePeriod q => ⟨"2610.5",reliefRows q⟩
  | .securedDecember q => ⟨"2617",[penaltyRow false false q]⟩
  | .securedApril q => ⟨"2618",[penaltyRow false true q]⟩
  | .shiftedDay second hs closed close => ⟨"2619",[lateCalendar second hs closed close]⟩
  | .ordinaryCost q => ⟨"2621",feeRows q⟩
  | .ordinaryPartial b c tax costs amt => ⟨"2636",[acceptedPart b c tax costs amt]⟩
  | .electedDecember q => ⟨"2704",[penaltyRow true false q]⟩
  | .electedApril q => ⟨"2705",[penaltyRow true true q]⟩
  | .electedDay second hs closed close => ⟨"2705.5",[lateCalendar second hs closed close]⟩
  | .electedCost q => ⟨"2706",feeRows q⟩
  | .electedPartial b c tax costs amt => ⟨"2708",[acceptedPart b c tax costs amt]⟩

abbrev propertyDelinquencyRule := readPlan delinquencyPlan
theorem propertyDelinquency_cases (k : String) (x : DelinquencyQuestion) (r : Judgments Effect) :
    resolve (propertyDelinquencyRule k) x=some r ↔ permits (propertyDelinquencyRule k) x r :=
  prescribed_effect _ _ _

def noticeMarch (day : Nat) : BillNotice :=
  ⟨true,⟨2026,3,14⟩,true,some ⟨2026,4,day⟩,false,false,false,false,2026,false⟩
def alternativeBill (second : Bool) :=
  {BillPayment.mailedBill second true with localResolutionSplitsPersonal := true}
theorem thirtieth_day_with_a_revised_bill :
    daysToPay (noticeMarch 13) ∧ ¬daysToPay (noticeMarch 14) := by decide +kernel
end TaxLaw.RealtyCollectionsLaw
