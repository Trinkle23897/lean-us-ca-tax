import TaxLaw.CheckCaliforniaHazardousNotice
import TaxLaw.Home

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California


inductive Channel where
  | usMail | independent | authorizedWebsite | authorizedPhone | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure PropertyReceipt where
  method : Channel
  electronicUnder2503_1or2 : Bool
  redemptionUnder3707a : Bool
  sealed : Bool
  addressCorrect : Bool
  postageOrFeePrepaid : Bool
  irsListedOrCollectorApproved : Bool
  legalDue : Date
  dueMinute : Nat
  businessDayAfterDelinquency : Date
  received : Date
  receiptMinute : Nat
  postmarkOrExternalShipmentProof : Option Date
  earlierMailingAcceptedByCollector : Option Date
  provenElectronicCompletion : Option Date
  deriving Repr, ToJson, FromJson

structure DeemedReceipt where
  date : Date
  agencyMayRefuseLateArrival : Bool
  deriving Repr, ToJson, DecidableEq

def digital (x : PropertyReceipt) := x.method == .authorizedWebsite || x.method == .authorizedPhone

def creditedByMethod (x : PropertyReceipt) : Bool :=
  !x.redemptionUnder3707a &&
  ((digital x && !x.electronicUnder2503_1or2) ||
   (x.sealed && x.addressCorrect && x.postageOrFeePrepaid &&
    (x.method == .usMail || (x.method == .independent && x.irsListedOrCollectorApproved &&
      (x.received.stamp < x.businessDayAfterDelinquency.stamp ||
        (x.received == x.businessDayAfterDelinquency && x.receiptMinute ≤ 1020))))))

def section2512Method (x : PropertyReceipt) : Prop :=
  ¬x.redemptionUnder3707a ∧
    ((¬x.electronicUnder2503_1or2 ∧ (x.method = .authorizedPhone ∨ x.method = .authorizedWebsite)) ∨
     ((x.method = .usMail ∨ (x.method = .independent ∧
        (x.received.stamp < x.businessDayAfterDelinquency.stamp ∨
          (x.receiptMinute ≤ 17*60 ∧ x.received = x.businessDayAfterDelinquency)) ∧
        x.irsListedOrCollectorApproved)) ∧ x.sealed ∧ x.postageOrFeePrepaid ∧ x.addressCorrect))

theorem receiptMethod_agrees (x : PropertyReceipt) : creditedByMethod x ↔ section2512Method x := by
  simp [creditedByMethod,section2512Method,digital]; grind

def dayEvidence (x : PropertyReceipt) : Bool :=
  x.legalDue.valid && x.received.valid && x.receiptMinute < 1440 && x.dueMinute < 1440 &&
  (x.method != .independent || x.businessDayAfterDelinquency.valid) &&
  (if digital x then x.provenElectronicCompletion.any Date.valid else
    x.postmarkOrExternalShipmentProof.all (fun d => d.valid && d.stamp ≤ x.received.stamp) &&
    x.earlierMailingAcceptedByCollector.all (fun d => d.valid && d.stamp ≤ x.received.stamp) &&
    (x.postmarkOrExternalShipmentProof.isSome || x.earlierMailingAcceptedByCollector.isSome ||
      (x.legalDue.year ≥ 2026 && x.received.year ≥ 2026)))

def earlierDispatch (x : PropertyReceipt) : Date :=
  let main := x.postmarkOrExternalShipmentProof.getD x.received
  let proof := x.earlierMailingAcceptedByCollector.getD main
  if proof.stamp < main.stamp then proof else main

def receiptDate (x : PropertyReceipt) : DeemedReceipt :=
  let credit := if digital x then x.provenElectronicCompletion.getD x.received else earlierDispatch x
  let last := Home.ordinal x.legalDue+30
  ⟨credit,x.method == .usMail && (Home.ordinal x.received > last ||
     (Home.ordinal x.received == last && x.receiptMinute > x.dueMinute))⟩

def allowableDate (x : PropertyReceipt) (a : DeemedReceipt) : Prop :=
  let mark := x.postmarkOrExternalShipmentProof.getD x.received
  let proof := x.earlierMailingAcceptedByCollector.getD mark
  ((digital x ∧ a.date = x.provenElectronicCompletion.getD x.received) ∨
    (¬digital x ∧ ((a.date = mark ∧ mark.stamp ≤ proof.stamp) ∨
      (a.date = proof ∧ proof.stamp < mark.stamp)))) ∧
  (a.agencyMayRefuseLateArrival ↔ x.method = .usMail ∧
    (Home.ordinal x.legalDue+30 < Home.ordinal x.received ∨
      (x.dueMinute < x.receiptMinute ∧ Home.ordinal x.legalDue+30 = Home.ordinal x.received)))

def dispatchReview := "Check dispatch and payment proof. The county-receipt fallback was added in 2026."

def dispatchRun (x : PropertyReceipt) : Outcome DeemedReceipt :=
  recordWhen (x.legalDue.year ≥ 2025 && creditedByMethod x) (dayEvidence x) dispatchReview (receiptDate x)

def dispatchLaw (x : PropertyReceipt) : Outcome DeemedReceipt → Prop :=
  recordLaw (section2512Method x ∧ x.legalDue.year ≥ 2025) (dayEvidence x) dispatchReview (allowableDate x)

theorem dispatch_agrees (x : PropertyReceipt) (y : Outcome DeemedReceipt) :
    dispatchRun x = y ↔ dispatchLaw x y := by
  apply record_agrees
  · simp [receiptMethod_agrees,and_comm]
  · rfl
  · rintro ⟨d,b⟩
    simp only [receiptDate,earlierDispatch,allowableDate,DeemedReceipt.mk.injEq]
    rw [bool_equivalence _ b]
    simp
    grind

def countyMail : PropertyReceipt :=
  ⟨.usMail,false,false,true,true,true,false,⟨2025,4,10⟩,1020,⟨2025,4,11⟩,⟨2025,5,10⟩,
    1020,some ⟨2025,4,11⟩,some ⟨2025,4,10⟩,none⟩

def remittedProperty : Rule := rule dispatchLaw dispatchRun dispatch_agrees countyMail

theorem refusal_date_and_fallback :
    dispatchRun countyMail = .ordinary ⟨⟨2025,4,10⟩,false⟩ ∧
    dispatchRun {countyMail with receiptMinute := 1021} = .ordinary ⟨⟨2025,4,10⟩,true⟩ ∧
    dispatchRun {countyMail with
      postmarkOrExternalShipmentProof := none,
      earlierMailingAcceptedByCollector := none} = .needs dispatchReview ∧
    dispatchRun {countyMail with
      legalDue := ⟨2026,4,10⟩,received := ⟨2026,4,9⟩,
      postmarkOrExternalShipmentProof := none,earlierMailingAcceptedByCollector := none} =
      .ordinary ⟨⟨2026,4,9⟩,false⟩ := by decide +kernel

structure DefaultSale where
  sale : Date
  redeemedBeforeFinalBusinessClose : Bool
  boardMinimumCents : Nat
  collectorMinimumCents : Nat
  wholeDelinquencyCents : Nat
  delinquencyRedeemed4131OrCancelled4985AfterPriceFixed : Nat
  specialAssessmentOrDirectChargeReducedOrRemoved : Bool
  resultingDefaultTaxDropCents : Nat
  resultingTotalRedemptionDropCents : Nat
  highestBidCents : Option Nat
  deriving Repr, ToJson, FromJson

structure SaleAuthority where
  collectorPriceWithinReductionPower : Bool
  sellAtSetTimeAndPlaceToHighestBidder : Bool
  deriving Repr, ToJson, DecidableEq

def pricePermitted (x : DefaultSale) : Bool :=
  x.collectorMinimumCents == x.boardMinimumCents ||
  (x.collectorMinimumCents < x.boardMinimumCents &&
    ((x.wholeDelinquencyCents > 0 &&
      (x.boardMinimumCents-x.collectorMinimumCents)*x.wholeDelinquencyCents ≤
        x.boardMinimumCents*x.delinquencyRedeemed4131OrCancelled4985AfterPriceFixed) ||
     (x.sale.year ≥ 2026 && x.specialAssessmentOrDirectChargeReducedOrRemoved &&
       x.resultingDefaultTaxDropCents > 0 && x.resultingTotalRedemptionDropCents > 0)))

def auctionFloor (x : DefaultSale) : Prop :=
  let reduction := x.boardMinimumCents-x.collectorMinimumCents
  x.collectorMinimumCents = x.boardMinimumCents ∨
   (x.boardMinimumCents > x.collectorMinimumCents ∧
    ((0 < x.resultingTotalRedemptionDropCents ∧ 0 < x.resultingDefaultTaxDropCents ∧
       x.specialAssessmentOrDirectChargeReducedOrRemoved ∧ 2026 ≤ x.sale.year) ∨
     (x.wholeDelinquencyCents ≠ 0 ∧ reduction*x.wholeDelinquencyCents ≤
       x.delinquencyRedeemed4131OrCancelled4985AfterPriceFixed*x.boardMinimumCents)))

theorem floor_agrees (x : DefaultSale) : pricePermitted x ↔ auctionFloor x := by
  simp [pricePermitted,auctionFloor]; grind

def saleReview := "Supply sale date, original delinquency, and redeemed or canceled portion."

def defaultSaleRun (x : DefaultSale) : Outcome SaleAuthority :=
  recordWhen (x.sale.year ≥ 2025 && !x.redeemedBeforeFinalBusinessClose)
    (x.sale.valid && x.delinquencyRedeemed4131OrCancelled4985AfterPriceFixed ≤ x.wholeDelinquencyCents)
    saleReview ⟨pricePermitted x,pricePermitted x && x.highestBidCents.any (· ≥ x.collectorMinimumCents)⟩

def defaultSaleLaw (x : DefaultSale) : Outcome SaleAuthority → Prop :=
  recordLaw (¬x.redeemedBeforeFinalBusinessClose ∧ x.sale.year ≥ 2025)
    (x.delinquencyRedeemed4131OrCancelled4985AfterPriceFixed ≤ x.wholeDelinquencyCents ∧ x.sale.valid)
    saleReview fun a =>
     (a.collectorPriceWithinReductionPower ↔ auctionFloor x) ∧
     (a.sellAtSetTimeAndPlaceToHighestBidder ↔ ∃ n, x.highestBidCents = some n ∧
       x.collectorMinimumCents ≤ n ∧ auctionFloor x)

theorem defaultSale_agrees (x : DefaultSale) (y : Outcome SaleAuthority) :
    defaultSaleRun x = y ↔ defaultSaleLaw x y := by
  apply record_agrees
  · simp [and_comm]
  · simp [and_comm]
  · rintro ⟨p,s⟩
    simp only [SaleAuthority.mk.injEq]
    rw [bool_equivalence _ p,bool_equivalence _ s]
    cases x.highestBidCents <;> simp [floor_agrees,and_comm]

def parcelBid : DefaultSale := ⟨⟨2025,11,3⟩,false,1000000,900000,500000,50000,true,2000,2000,some 900000⟩
def taxSale : Rule := rule defaultSaleLaw defaultSaleRun defaultSale_agrees parcelBid

theorem exactly_proportional_reduction :
    defaultSaleRun parcelBid = .ordinary ⟨true,true⟩ ∧
    defaultSaleRun {parcelBid with collectorMinimumCents := 899999} = .ordinary ⟨false,false⟩ ∧
    defaultSaleRun {parcelBid with collectorMinimumCents := 899999,sale := ⟨2026,2,1⟩} =
      .ordinary ⟨true,true⟩ := by decide +kernel

end TaxLaw.CheckCalifornia.Amendment
