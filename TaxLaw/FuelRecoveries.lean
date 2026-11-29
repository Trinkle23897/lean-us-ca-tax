import TaxLaw.ExciseFuel
namespace TaxLaw.SpecialExcise
open SourceReading Procedure Merchants Lean
structure Consumed where
  taxableFarmBusinessGas : Nat
  otherEligibleGas : Nat
  eligibleNontaxableDiesel : Nat
  timelyValidQuarterlyClaimIfAllowed : Bool
  uniqueFullyTaxedOrdinaryUndyedRoadFuelUltimatePurchaserNoOtherException : Bool
  deriving Repr,ToJson,FromJson
def fuelUse (x : Consumed) : Marketplace.FuelUse :=
  let gas := 183*x.otherEligibleGas
  let diesel := 243*x.eligibleNontaxableDiesel
  let quarter := x.timelyValidQuarterlyClaimIfAllowed && gas+diesel≥750000
  ⟨183*x.taxableFarmBusinessGas,gas,diesel,if quarter then gas else 0,if quarter then diesel else 0⟩
structure Replenish where
  quarterlyThresholdMet : Bool
  quarterlyPayableMills : Nat
  remainingIncomeCreditMills : Nat
  nonrefundableTankMills : Nat
  deriving Repr,DecidableEq,ToJson
def claims (x : Consumed) : Replenish :=
  let u := fuelUse x
  ⟨decide (u.amount6421+u.amount6427≥750000),u.timelyClaimPayable6421+u.timelyClaimPayable6427,
     Marketplace.counted u,x.taxableFarmBusinessGas+x.otherEligibleGas+x.eligibleNontaxableDiesel⟩
theorem credit_or_quarterly (x : Consumed) :
    (claims x).remainingIncomeCreditMills + (claims x).quarterlyPayableMills +
      (claims x).nonrefundableTankMills =
        184*(x.taxableFarmBusinessGas+x.otherEligibleGas)+244*x.eligibleNontaxableDiesel := by
  unfold claims Marketplace.counted fuelUse
  dsimp
  split <;> omega
def farmGas : Article "US:6420" :=
  ⟨direct Consumed.uniqueFullyTaxedOrdinaryUndyedRoadFuelUltimatePurchaserNoOtherException
    (fun x => (fuelUse x).farm6420)⟩
def offHighway : Article "US:6421" :=
  ⟨direct Consumed.uniqueFullyTaxedOrdinaryUndyedRoadFuelUltimatePurchaserNoOtherException claims⟩
def nonRoad : Article "US:6427" := ⟨offHighway.rule⟩
def quarters (x : Consumed) : Except String Replenish :=
  if !x.uniqueFullyTaxedOrdinaryUndyedRoadFuelUltimatePurchaserNoOtherException then
    .error "Taxable final purchaser only. No double claims, passenger, aircraft, exempt entity, §6421(e)(2)(C) or prior quarter exceptions."
  else .ok (claims x)
def atThreshold (enough filed : Bool) : Consumed :=
  ⟨1000,if enough then 1027 else 1026,2313,filed,true⟩
structure AviationMix where
  saleOrUse : Date
  eligibleRegisteredQualified40B : Bool
  lifecycleReduction : Nat
  sustainableGallons : Nat
  allowable45ZDisregardingA1A : Bool
  alreadyAllowedAtJuly4 : Bool
def overlap45Z (x : AviationMix) :=
  x.allowable45ZDisregardingA1A &&
    (x.saleOrUse.stamp ≥ (⟨2025,7,4⟩:Date).stamp || !x.alreadyAllowedAtJuly4)
def mixture (x : AviationMix) :=
  x.saleOrUse.valid2025 && x.saleOrUse.month≤9 &&
   x.eligibleRegisteredQualified40B && x.lifecycleReduction≥50 && !overlap45Z x
def sustainableCredit : Article "US:6426" :=
   ⟨direct mixture (fun x => x.sustainableGallons*(125+min 50 (x.lifecycleReduction-50)))⟩
structure Stock where
  soldBeforeAndOnHandUnusedForSaleOct2028 : Bool
  tax4071or4081 : Nat
  applicableNewTax : Nat
  barredFuelStock : Bool
  requested : Date
  reimbursedOrConsented : Date
  filed : Date
def floorStock : Article "US:6412" :=
  ⟨direct (fun x : Stock => x.soldBeforeAndOnHandUnusedForSaleOct2028 && !x.barredFuelStock &&
      x.requested.year<2029 && x.reimbursedOrConsented.stamp≤(⟨2029,3,31⟩:Date).stamp &&
      x.filed.stamp≤(⟨2029,3,31⟩:Date).stamp)
     (fun x => x.tax4071or4081-x.applicableNewTax)⟩
def burdenPassed : Article "US:6415" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (overpaidByCollector,repaid,consent) := q
    overpaidByCollector && (repaid || consent))⟩
def makerRefund : Article "US:6416" :=
   ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
     let (exemptA2,neverIncludedOrCollected,repaidBuyer,b2VendorPaidPromiseOrWrittenPermission,filedBuyerConsent) := q
     exemptA2 || neverIncludedOrCollected || repaidBuyer || b2VendorPaidPromiseOrWrittenPermission || filedBuyerConsent)⟩
def wagerRepayment : Article "US:6419" :=
   ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (exceptionB,notCollectedRepaidOrFiledConsent,laidOff,alsoSatisfiedOriginal) := q
    exceptionB || (notCollectedRepaidOrFiledConsent && (!laidOff || alsoSatisfiedOriginal)))⟩
def burdenProof : Article "US:6423" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (boreUltimateBurden,repaidUnconditionally,ownerFunds,ownerWrittenConsentFiled,ownerBoreOrRepaid) := q
    boreUltimateBurden || repaidUnconditionally || (ownerFunds && ownerWrittenConsentFiled && ownerBoreOrRepaid))⟩
end TaxLaw.SpecialExcise
