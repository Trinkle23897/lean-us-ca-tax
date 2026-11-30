import TaxLaw.ControlAcrossCompanies
import TaxLaw.EstateStockRepurchases

namespace TaxLaw.CorporateEarningsLaw
open Lean

structure BuyerEarnings where
  amount : Nat
  attributableToStockHeld958a : Bool
  usHolder951b : Bool
  sellerOrRelated267b707b : Bool
  earnedWhileHeldAndCFC : Bool
  deriving Repr, FromJson, ToJson
def allowedBuyerEarnings (foreign : Bool) (e : BuyerEarnings) :=
  Sections.earnedPortion foreign (e.attributableToStockHeld958a && e.usHolder951b)
    e.sellerOrRelated267b707b e.earnedWhileHeldAndCFC e.amount
structure TestedBuyerDividend where
  amount : Nat
  subjectToChapter1 : Bool
  cfcEarningsUnderReg13047 : Bool
  deriving Repr, FromJson, ToJson
def neitherCovered (t : TestedBuyerDividend) := !t.subjectToChapter1 && !t.cfcEarningsUnderReg13047
def aggregateTest (ds : List TestedBuyerDividend) := (ds.map (·.amount)).sum
structure AcquisitionProfits where
  buyerEarnings : List BuyerEarnings
  issuerEarnings : Nat
  buyerDividendForSeller : List TestedBuyerDividend := []
  buyerDividendsForOtherTransferors : List TestedBuyerDividend := []
  attributionTaxExposureNoDuplicationAndRegulationsSatisfied : Bool
  deriving Repr, FromJson, ToJson
structure RelatedAcquisition where
  parties : PurchaserControl
  price : Price304
  issuerShares : ShareExit
  estate : Option EstateDistribution := none
  foreignBuyer : Bool := false
  foreignIssuer : Bool := false
  affiliate1504aTransfer : Bool := false
  buyerAndIssuerAdjustmentsEstablished : Bool
  profits : AcquisitionProfits
  deriving Repr, FromJson, ToJson
def saleParties (x : RelatedAcquisition) :=
  if ready304Parties x.parties then Sections.whoRedeems (relatedParties x.parties) else none
def salePrice304 (x : RelatedAcquisition) := subject304 x.issuerShares.on x.price
def availableBuyer (x : RelatedAcquisition) :=
  (x.profits.buyerEarnings.map (allowedBuyerEarnings x.foreignBuyer)).sum

-- Reg. §1.304-7(b),(c). The denominator is the hypothetical
-- *acquirer* dividend across this acquisition. Exclude issuer E&P.
-- Prior facts disregard the prohibited downward CFC attribution
-- and any arrangement used principally to avoid the rule.
def exposure304 (x : RelatedAcquisition) :=
  x.profits.buyerDividendForSeller ++ x.profits.buyerDividendsForOtherTransferors
def relatedEarnings (x : RelatedAcquisition) (subject : Nat) : Payout.RelatedSale :=
  let c := relatedParties x.parties
  let slices := exposure304 x
  ⟨c.issuedControlsBuyer,c.sellersInIssuer,c.sellersInBuyer,subject,false,x.foreignBuyer,availableBuyer x,
    aggregateTest slices,aggregateTest (slices.filter neitherCovered),x.profits.issuerEarnings,x.issuerShares.on.stamp⟩
def accountedExposure (x : RelatedAcquisition) (payment : Nat) :=
  let a := x.profits
  a.attributionTaxExposureNoDuplicationAndRegulationsSatisfied &&
    (x.parties.multipleTransferors || a.buyerDividendsForOtherTransferors.isEmpty) &&
    (!x.foreignBuyer || aggregateTest a.buyerDividendForSeller == min (availableBuyer x) payment)
def exchangedForDeath (x : RelatedAcquisition) : Option Nat := do
  let some e := x.estate | return 0
  guard (e.on.stamp == x.issuerShares.on.stamp && e.distributed == salePrice304 x)
  let d ← estatePayment303 e
  return d.asExchange303
structure AcquisitionSplit where
  attributedTo : Sections.Whose
  propertyAmount : Nat
  exchange303 : Nat
  exchange302 : Nat
  disallowForeignBuyerProfits : Bool
  buyerDividend : Nat
  issuerDividend : Nat
  residual301 : Nat
  deriving DecidableEq, Repr, ToJson
def relatedSplit (ca : Bool) (x : RelatedAcquisition) : Option AcquisitionSplit := do
  let who ← saleParties x
  guard (x.buyerAndIssuerAdjustmentsEstablished && relatedPriceValid x.issuerShares.on x.price)
  let amount := salePrice304 x
  let first ← exchangedForDeath x
  let a ← classifyExit true ca x.issuerShares
  let bySale := DRD.ratio a.exchanged a.total (amount-first)
  let subject := amount-first-bySale
  guard (accountedExposure x subject)
  let payment := relatedEarnings x subject
  let .distribution _ buyer issuer left := Payout.related ca payment | none
  return ⟨who,amount,first,bySale,Payout.noAcquirerEP ca payment,buyer,issuer,left⟩

-- The holder retains issuer stock and transfers a smaller block
-- to its subsidiary. The seller retains constructive control.
def relatedHolder : ShareExit :=
  {on := familyExitDate,holder := .corporation,before := heldRegisters,
   after := ⟨[commonBlock 1 90 90 [[]],
    commonBlock 2 10 10 [[.via (.fromCorporation 1 1),.via (.fromCorporation 9 10)]]],true,true⟩,
   propertyRedemptionAndShareClassesVerified := true,essentiallyDifferentAtShareholder := some false}
def foreignReceipt304 (neither : Nat) : RelatedAcquisition :=
  let profits : AcquisitionProfits :=
    {buyerEarnings := [⟨49000,true,true,true,true⟩,⟨20000,true,true,true,false⟩],issuerEarnings := 51000,
     buyerDividendForSeller := [⟨neither,false,false⟩,⟨49000-neither,true,false⟩],
     attributionTaxExposureNoDuplicationAndRegulationsSatisfied := true}
  {parties := dualControl true,price := {cashAndOtherProperty := 100000},issuerShares := relatedHolder,
   foreignBuyer := true,buyerAndIssuerAdjustmentsEstablished := true,profits}
def deemedDividend304 (x : RelatedAcquisition) (state : Bool) :=
  (relatedSplit state x).map fun d => (d.buyerDividend,d.issuerDividend,d.residual301)
theorem issuer_earnings_excluded_from_foreign_test :
    deemedDividend304 (foreignReceipt304 24500) false = some (49000,51000,0) ∧
    deemedDividend304 (foreignReceipt304 24501) false = some (0,51000,49000) ∧
    deemedDividend304 (foreignReceipt304 24501) true = some (0,51000,49000) ∧
    deemedDividend304 (foreignReceipt304 49001) true = none := by decide +kernel
theorem foreign_state_effective_day :
    let sale := relatedEarnings (foreignReceipt304 24501) 100000
    !Payout.noAcquirerEP true {sale with acquisitionStamp := 20141231} ∧
    Payout.noAcquirerEP true {sale with acquisitionStamp := 20150101} := by decide +kernel
theorem acquired_profit_priority (ca : Bool) (x : RelatedAcquisition) (n : Nat)
    (parent : Bool) (buyer issuer left : Nat)
    (settled : Payout.related ca (relatedEarnings x n) = .distribution parent buyer issuer left) :
    buyer+issuer+left = n :=
  Payout.buyer_then_issuer _ _ _ _ _ _ settled
end TaxLaw.CorporateEarningsLaw
