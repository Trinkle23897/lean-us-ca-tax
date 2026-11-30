import TaxLaw.WithheldAnnualCredit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- Payable dollars before the income-tax-only exclusions. Subtract
    only §6421 or §6427 claims actually timely filed and payable. -/
structure FuelRefundClaims where
  farm : Nat
  otherGas : Nat
  otherFuel : Nat
  paidDirectly6421 : Nat
  paidDirectly6427 : Nat
  timelyAndPayableConfirmed : Bool
  deriving Repr, ToJson, FromJson

def fuelRefundFacts (x : FuelRefundClaims) : Marketplace.FuelUse :=
  ⟨x.farm,x.otherGas,x.otherFuel,x.paidDirectly6421,x.paidDirectly6427⟩
def fuelRefundKnown (x : FuelRefundClaims) :=
  x.timelyAndPayableConfirmed && x.paidDirectly6421 ≤ x.otherGas && x.paidDirectly6427 ≤ x.otherFuel
def credit34 (x : FuelRefundClaims) := Marketplace.counted (fuelRefundFacts x)

theorem no_double_fuel_refund (x : FuelRefundClaims) (ok : fuelRefundKnown x) :
    credit34 x + x.paidDirectly6421 + x.paidDirectly6427 = x.farm+x.otherGas+x.otherFuel := by
  simp only [fuelRefundKnown,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Marketplace.separate_fuel_claims (fuelRefundFacts x) ok.1.2 ok.2

structure WithheldForeign where
  partnership1446 : Nat
  otherChapter3A : Nat
  election6013gOrH : Bool
  recipientAndAttributionVerified : Bool
  deriving Repr, ToJson, FromJson

def credit33 (x : WithheldForeign) := x.partnership1446+x.otherChapter3A
def refundable33 (x : WithheldForeign) :=
  x.partnership1446 + if x.election6013gOrH then x.otherChapter3A else 0

/-- Two measures under §6401(a) and (b). Their transactions may
    overlap, so they remain separate measures in the result. -/
structure PaymentsReview where
  taxSubtitleA : Nat
  allowedABDG : Nat
  wage : WithholdingLedger
  foreign : WithheldForeign
  fuel : FuelRefundClaims
  otherRefundableIncluding32 : Nat
  paidTaxAfterApplicableLimit : Nat
  paymentsAndAllowedAmountsVerified : Bool
  deriving Repr, ToJson, FromJson

def overpaymentKnown (x : PaymentsReview) :=
  withholdingKnown x.wage && x.foreign.recipientAndAttributionVerified && fuelRefundKnown x.fuel &&
    x.paymentsAndAllowedAmountsVerified
def paymentRebate (x : PaymentsReview) : Marketplace.Rebate :=
  let ordinary := wageCredit31Dollars x.wage + other31Dollars x.wage + credit34 x.fuel +
    x.otherRefundableIncluding32
  ⟨x.taxSubtitleA,x.allowedABDG,ordinary,x.foreign.partnership1446,x.foreign.otherChapter3A,
    x.foreign.election6013gOrH,x.paidTaxAfterApplicableLimit⟩
def collectedExcess (x : PaymentsReview) := Marketplace.excess (paymentRebate x)
def excessMeasures (x : PaymentsReview) :=
  let k := overpaymentKnown x
  [money k (collectedExcess x).1, money k (collectedExcess x).2,
   requireReview (!k) "Check subtitle A, other refundable credits, collection or assessment dates and claim overlap."]

def fuelPaymentRows (x : FuelRefundClaims) : CreditRows :=
  let k := fuelRefundKnown x
  [[money k (credit34 x), requireReview (!k) "Reconcile §§6420/21/27 amounts and timely payable claims."],
   [money k x.farm],[money k (x.otherGas-x.paidDirectly6421)],
   [money k (x.otherFuel-x.paidDirectly6427)],
   [money k (x.paidDirectly6421+x.paidDirectly6427)]]

def excessPaymentRows (x : PaymentsReview) : CreditRows :=
  let k := overpaymentKnown x
  [[money k (collectedExcess x).2],
   [money k (collectedExcess x).1,requireReview (!k) "Verify all refundable and reducing credits."],
   [money k (refundable33 x.foreign),money k (credit33 x.foreign-refundable33 x.foreign)],
   [note (k && x.taxSubtitleA == 0) "Absence of tax liability alone leaves overpayment status available."]]

def paymentReview : PaymentsReview :=
  ⟨20000,1000,wageYear2025,⟨1200,400,false,true⟩,⟨50,220,350,100,300,true⟩,800,0,true⟩
theorem tax_paid_and_tax_deemed :
    credit34 paymentReview.fuel = 220 ∧ credit33 paymentReview.foreign = 1600 ∧
    collectedExcess paymentReview = (1030,0) ∧
    collectedExcess {paymentReview with foreign := {paymentReview.foreign with election6013gOrH := true}} =
      (1430,0) := by decide +kernel

inductive CollectionCredits where
  | chapter24Amounts (x : WithholdingLedger)
  | employeeCorrection (x : WageReturnClaim)
  | withholdingAlien (x : WithheldForeign)
  | fuelPayments (x : FuelRefundClaims)
  | deemedExcess (x : PaymentsReview)
  | excessReference (x : PaymentsReview)
  deriving Repr, ToJson, FromJson

def collectionCreditTerms : CollectionCredits → Plan CreditEffect
  | .chapter24Amounts x => ⟨"US:31",wageCreditRows x⟩
  | .employeeCorrection x => ⟨"US:6413",socialProtectionRows x⟩
  | .withholdingAlien x => ⟨"US:33",[[money x.recipientAndAttributionVerified (credit33 x),
     requireReview (!x.recipientAndAttributionVerified) "Determine amounts properly withheld under chapter 3 subchapter A."]]⟩
  | .fuelPayments x => ⟨"US:34",fuelPaymentRows x⟩
  | .deemedExcess x => ⟨"US:6401",excessPaymentRows x⟩
  | .excessReference x => ⟨"US:37",[excessMeasures x]⟩

abbrev creditedAtSourceRule := readPlan collectionCreditTerms
theorem creditedAtSource_cases (k : String) (x : CollectionCredits) (v : Judgments CreditEffect) :
    resolve (creditedAtSourceRule k) x = some v ↔ permits (creditedAtSourceRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.BusinessCreditsLaw
