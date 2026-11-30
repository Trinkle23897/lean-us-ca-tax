import TaxLaw.AssetPurchaseReading
import TaxLaw.IssuerTaxWithPayments
import TaxLaw.SuccessorOperatingReturn

namespace TaxLaw.CorporateEarningsLaw
open Lean
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

-- A calendar-year independent domestic selling affiliate owns
-- all shares. Year-end sale for cash. Target holds land and
-- zero-basis goodwill. Earlier operating taxes are settled.
-- New target bears the incremental tax in both ADSP and AGUB.
structure PurchaseTaxBooks where
  landBasis : Nat
  stockBasis : Nat
  deriving Repr, FromJson, ToJson
structure PurchaseTaxYear where
  target : Corp.Corporation2025
  seller : Corp.Corporation2025
  election : Election338
  price : Nat
  landValue : Nat
  us : PurchaseTaxBooks
  ca : PurchaseTaxBooks
  federalPayments : DepositHistory
  -- Includes separate taxable returns, §332 for the deemed
  -- liquidation, asset classifications, adjustments, liabilities,
  -- payment methods and deduction of the state tax this year.
  regularPositiveIncomeAndDomesticScopeConfirmed : Bool
  deriving Repr, FromJson, ToJson
def validTaxBooks (x : PurchaseTaxYear) (b : PurchaseTaxBooks) :=
  max b.landBasis b.stockBasis ≤ x.price && b.landBasis ≤ x.landValue
def targetAtPrice (x : PurchaseTaxYear) (incurred : Nat) :=
  let n := x.price+incurred
  Corp.calculate (Payout.gainCompany x.target ((n:Int)-x.us.landBasis) ((n:Int)-x.ca.landBasis))

-- Reg. §1.338-4(e). For these rates the additional tax before
-- rounding is 21% of federal gain plus (1 - 21%) of state tax.
-- Start at the algebraic solution, then verify the fixed point
-- using actual rounded 2025 corporate returns.
def fundedDeemedSale (x : PurchaseTaxYear) (base : Int) : Option Nat :=
  let f := 210000
  let c := 79*884
  let n := DRD.ratio 1 (1000000-f-c) (f*(x.price-x.us.landBasis)+c*(x.price-x.ca.landBasis))
  [n,n-1,n+1,n-2,n+2,n-3,n+3].find? (fun extra =>
    (targetAtPrice x extra).toOption.any (fun t => t.netTax == base+extra))
theorem additional_tax_is_self_consistent (x : PurchaseTaxYear) (base : Int) (n : Nat)
    (h : fundedDeemedSale x base = some n) :
    (targetAtPrice x n).toOption.any (fun t => t.netTax == base+n) := by
  unfold fundedDeemedSale at h
  have verified := List.find?_some h
  exact verified

def purchasePool (x : PurchaseTaxYear) (b : PurchaseTaxBooks) (extra : Nat) : TargetAcquisition :=
  let price : PriceOnPurchase :=
    {recentAmountRealizedBeforeCharges := x.price,recentBuyerCostBeforeCharges := x.price,
     oldLiabilities := extra,newLiabilities := extra,deemedTaxAndOtherAdjustmentsVerified := true}
  {election := x.election,prices := some price,
   assets := some ⟨[⟨.other,x.landValue,0,b.landBasis⟩],0,some 0,true⟩}
structure TargetYearAmounts where
  election : Decision338
  incrementalTax : Nat
  landUS : Nat
  landCA : Nat
  goodwill : Nat
  sellerTaxes : CompanyTaxes
  targetTaxes : CompanyTaxes
  federalInstallments : FederalEstimatedPayments
  federalAccount : ReturnBalance
  deriving Repr, DecidableEq, ToJson
def annualAcquisition (x : PurchaseTaxYear) : Option TargetYearAmounts := do
  let form := x.election
  let d ← decision338 form
  let s ← purchaseDay form
  guard (x.regularPositiveIncomeAndDomesticScopeConfirmed && d.stateBound && d.acquired.stamp == 20251231 &&
    newValue338 s == liveValue338 s && x.price > 0 &&
    (form.side == .ordinary || form.side == .domesticAffiliate) &&
    singleLossBase x.seller && singleLossBase x.target && !x.target.state.bankOrFinancial &&
    [x.us,x.ca].all (validTaxBooks x))
  let base ← (Corp.calculate x.target).toOption
  guard (base.federal.beforeLoss > 0 && base.california.tax > base.california.minimum &&
    base.caTaxDeductibleFederally == base.california.tax.toNat)
  let extra ← if d.elected then fundedDeemedSale x base.netTax else some 0
  let result ← if d.elected then (targetAtPrice x extra).toOption else some base
  guard (result.caTaxDeductibleFederally == result.california.tax.toNat)
  let (us,ca,goodwill) ← if d.elected then do
      let u ← transactionBasis (purchasePool x x.us extra)
      let c ← transactionBasis (purchasePool x x.ca extra)
      guard (u.totalGain == (x.price+extra-x.us.landBasis : Nat) &&
        c.totalGain == (x.price+extra-x.ca.landBasis : Nat) && u.purchaseGoodwill == c.purchaseGoodwill)
      pure (roundDollars u.basis,roundDollars c.basis,roundDollars u.purchaseGoodwill)
    else pure (x.us.landBasis,x.ca.landBasis,0)
  let recognized := fun b : PurchaseTaxBooks => if d.joint then 0 else x.price-b.stockBasis
  let seller ← (Corp.calculate (Payout.gainCompany x.seller (recognized x.us) (recognized x.ca))).toOption
  let estimated := if excludesFrom6655 d then base.federal else result.federal
  let year : FederalDepositYear :=
    ⟨.corporate (issuerFederalBase estimated) estimated.addedCAMT false,x.federalPayments,none,true⟩
  let deposits ← federalDepositAccount year
  let account := finalAccount result.federal.netTax deposits.payments none
  return ⟨d,extra,us,ca,goodwill,companyTaxLines seller,companyTaxLines result,deposits,account⟩
def deemedSaleReturnsRule (key : String) (x : PurchaseTaxYear) : Option (Resolution TargetYearAmounts) :=
  if ["US:338","US:6655","24451","24451.1"].contains key then
    (annualAcquisition x).map fun r => .onlyWhen true r r else none
theorem deemedSaleReturns_cases (k : String) (q : PurchaseTaxYear) (r : TargetYearAmounts) :
    resolve (deemedSaleReturnsRule k) q = some r ↔ permits (deemedSaleReturnsRule k) q r :=
  prescribed_effect _ _ _
def affiliateAcquired (elected joint : Bool) : PurchaseTaxYear :=
  let d : California.Date := ⟨2025,12,31⟩
  let shares : StockOnDay := ⟨d,[⟨1,100,250000,false,.purchaserGroup {obtained := d}⟩]⟩
  let e : Election338 := {targetAfterRedemption with
    history := [shares],form8023 := if elected then some ⟨2026,9,15⟩ else none,
    side := if joint then .domesticAffiliate else .ordinary,
    groupOrAffiliateOrSShareholdersSellRequiredInterest := true}
  ⟨Cases.company,Cases.company,e,250000,275000,⟨150000,165000⟩,⟨180000,180000⟩,
   ⟨businessHistory 0 0,true,[⟨1,⟨2025,4,15⟩,1914400⟩],{}⟩,true⟩
def taxFromAssetChoice (d joint : Bool) :=
  (annualAcquisition (affiliateAcquired d joint)).map fun v =>
    ((v.targetTaxes.totalTax,v.sellerTaxes.totalTax),
     (v.incrementalTax,v.landUS,v.landCA,v.goodwill),
     (v.federalInstallments.requiredCents.sum,v.federalAccount.balanceBeforeEstimatedPenalty,
       v.federalAccount.underpaymentAndQuickPenaltiesCents == 0))
set_option maxRecDepth 140000 in
set_option maxHeartbeats 14000000 in
theorem deemed_tax_in_price_vs_installments :
    taxFromAssetChoice false false = some ((27984,50722),(0,150000,180000,0),(1914400,0,true)) ∧
    taxFromAssetChoice true false = some ((63932,50722),(35948,275000,275000,10948),(1914400,2658200,true)) ∧
    taxFromAssetChoice true true = some ((63932,27984),(35948,275000,275000,10948),(4572600,2658200,false)) :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
