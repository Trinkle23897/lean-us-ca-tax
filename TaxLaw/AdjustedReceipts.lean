import TaxLaw.DigitalCredit
namespace TaxLaw.GoodsLaw
open Lean
deriving instance Repr,ToJson,FromJson for Shops.Cooperative
deriving instance Repr,ToJson,FromJson for Shops.Cancellation
-- Interest, if any, is from net surplus on the capital of a
-- corporation. Fees and labor are distinct portions of the total.
def membership (q : Shops.Cooperative) :=
  if q.costEmbedded > q.entire || q.initialOrPeriodicFee+q.monthlyLaborInLieuOrPart > q.entire then none
  else some (if Shops.cooperative q then q.entire-Shops.exemptFee q else q.entire)
theorem fees_preserve_price_floor (q : Shops.Cooperative) (n : Nat) :
   membership q = some n ↔ q.costEmbedded ≤ q.entire ∧
     q.initialOrPeriodicFee+q.monthlyLaborInLieuOrPart ≤ q.entire ∧
     (n = if q.producerOrConsumerMutualLawfulGroup ∧ q.usedForWelfareOrDistributedProportionately ∧
        q.interestBP ≤ 500 then max q.costEmbedded (q.entire-(q.initialOrPeriodicFee+q.monthlyLaborInLieuOrPart))
        else q.entire) := by
    simp [membership,Shops.cooperative,Shops.exemptFee];grind
def adjustedCar (later : Bool) (q : Shops.Cancellation) :=
   if !q.on.valid || q.on.year < 2026 || later != decide (q.on.stamp ≥ 20261001) then none
   else some (if q.usedVehicle11713_21or1784_43 then
     q.priceReturned + if later then q.restockingFee else q.optionPrice else 0)
theorem used_vehicle_edition (later : Bool) (q : Shops.Cancellation) (v : Nat) :
    adjustedCar later q = some v ↔ q.on.valid ∧ 2026 ≤ q.on.year ∧
     (later ↔ 20261001 ≤ q.on.stamp) ∧
     ((¬q.usedVehicle11713_21or1784_43 ∧ v=0) ∨
      (q.usedVehicle11713_21or1784_43 ∧
       ((q.on.stamp < 20261001 ∧ v=q.priceReturned+q.optionPrice) ∨
        (q.on.stamp ≥ 20261001 ∧ v=q.priceReturned+q.restockingFee)))) := by
   simp [adjustedCar];grind
-- For escrow, §6012.2(b) names gross receipts. Remove the
-- separately stated fee once from an otherwise applicable sale
-- measure. The guide test is on the actual price in subdivision (c).
structure Guide where
  used18014 : Bool
  ownerThroughLicensedNonPrincipalDealerOrQualifiedBroker : Bool
  buyerRemitsUseToHousingAndCommunityDevelopment : Bool
  currentPriceIncludingLocationAncillariesAndDocumentation : Option Nat
  approvedGuideSpecifiesModelAndManufacturer : Bool
  specifiedCurrentValue : Nat
  highestValueForAgeAndSize : Nat
  deriving Repr,ToJson,FromJson
def compareGuide (x : Guide) :=
  if x.used18014 && (x.ownerThroughLicensedNonPrincipalDealerOrQualifiedBroker ||
    x.buyerRemitsUseToHousingAndCommunityDevelopment)
  then x.currentPriceIncludingLocationAncillariesAndDocumentation.map fun paid =>
       some (min paid (if x.approvedGuideSpecifiesModelAndManufacturer then x.specifiedCurrentValue
            else x.highestValueForAgeAndSize))
  else some none
def HighGuide (x : Guide) := if x.approvedGuideSpecifiesModelAndManufacturer then
   x.specifiedCurrentValue else x.highestValueForAgeAndSize
def Guided (x : Guide) := x.used18014 ∧ (x.buyerRemitsUseToHousingAndCommunityDevelopment ∨
                                          x.ownerThroughLicensedNonPrincipalDealerOrQualifiedBroker)
theorem lower_documented_price (x : Guide) (v : Option Nat) :
   compareGuide x = some v ↔ (¬Guided x ∧ v = none) ∨
     (Guided x ∧ ∃ n a, v = some n ∧ x.currentPriceIncludingLocationAncillariesAndDocumentation = some a ∧
         n ≤ a ∧ n ≤ HighGuide x ∧ (n=a ∨ n=HighGuide x)) := by
   cases v <;> cases h : x.currentPriceIncludingLocationAncillariesAndDocumentation <;>
      simp [compareGuide,Guided,h,HighGuide] <;> grind
structure Escrow where
   newOrUsedMobilehome : Bool
   receiptsIncludingFee : Nat
   separatelyStatedFeeInReceipts : Nat
   deriving Repr,ToJson,FromJson
def excludingFee (x : Escrow) :=
    if !x.newOrUsedMobilehome || x.receiptsIncludingFee < x.separatelyStatedFeeInReceipts then none
    else some (x.receiptsIncludingFee - x.separatelyStatedFeeInReceipts)
theorem gross_without_separate_escrow (x : Escrow) (v : Nat) :
    excludingFee x = some v ↔ x.newOrUsedMobilehome ∧
      v + x.separatelyStatedFeeInReceipts = x.receiptsIncludingFee := by
    unfold excludingFee;grind
end TaxLaw.GoodsLaw
