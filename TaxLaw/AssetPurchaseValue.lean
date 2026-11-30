import TaxLaw.ElectingAnAssetPurchase

namespace TaxLaw.CorporateEarningsLaw
open Lean

-- Reg. §§1.338-4(c), 1.338-5(c),(d). Unlike the ownership
-- test, the gross-up fractions include §1504(a)(4) stock.
-- Nonrecent shares with different tax bases are separate lots.
structure PriceOnPurchase where
  recentAmountRealizedBeforeCharges : Nat
  sellingCosts : Nat := 0
  recentBuyerCostBeforeCharges : Nat
  capitalizedBuyerCosts : Nat := 0
  olderCostByBlock : List (Nat × Nat) := []
  oldLiabilities : Nat := 0
  newLiabilities : Nat := 0
  deemedTaxAndOtherAdjustmentsVerified : Bool
  deriving Repr, ToJson, FromJson
def costsComplete338 (s : StockOnDay) (x : PriceOnPurchase) :=
  let held := (s.stock.filter (older338 s)).map (·.id)
  let ids := x.olderCostByBlock.map Prod.fst
  x.deemedTaxAndOtherAdjustmentsVerified && ids.eraseDups.length == ids.length &&
    ids.length == held.length && held.all (fun id => ids.contains id)
def previousPrice (x : PriceOnPurchase) (b : TargetBlock) :=
  ((x.olderCostByBlock.find? (fun p => p.1 == b.id)).map Prod.snd).getD 0
structure DeemedPrices where
  beforeBuyerCosts : Rat
  grossedRecent : Rat
  nonrecentBasis : Rat
  nonrecentGain : Rat
  aggregateSale : Rat
  acquisitionBasis : Rat
  hypotheticalAcquisition : Rat
  deriving DecidableEq, Repr
def assetPrices (s : StockOnDay) (x : PriceOnPurchase) (gainElection : Bool) : Option DeemedPrices := do
  let allShares := liveValue338 s
  let recent := newValue338 s
  let old := oldValue338 s
  guard (validTargetStock s && threshold338 s && costsComplete338 s x &&
    recent > 0 && old+recent ≤ allShares)
  let scale : Rat := (x.recentBuyerCostBeforeCharges : Rat)/recent
  let preCosts := scale*(allShares-old : Nat)
  let grossed := preCosts+(x.capitalizedBuyerCosts : Rat)
  let ifElected := scale*old
  let oldBasis := if gainElection then ifElected else ((x.olderCostByBlock.map Prod.snd).sum : Rat)
  let recognized := if gainElection then
    (s.stock.filter (older338 s)).foldl
      (fun total lot => total+max 0 (scale*lot.value-previousPrice x lot)) 0
    else 0
  let adsp := ((x.recentAmountRealizedBeforeCharges : Rat)*allShares)/recent-x.sellingCosts+x.oldLiabilities
  guard (adsp ≥ 0)
  return ⟨preCosts,grossed,oldBasis,recognized,adsp,grossed+oldBasis+x.newLiabilities,
    grossed+ifElected+x.newLiabilities⟩

-- Reg. §1.338-6. Use a single aggregate Class VII residual. The
-- allocated Class I amount is actual cash. Excess over AGUB is
-- separately recognized as immediate ordinary income of new target.
inductive TargetAssetClass where
  | cash | traded | receivable | inventory | other | intangible197
  deriving DecidableEq, Repr, FromJson, ToJson
def allocationRank : TargetAssetClass → Nat
  | .cash => 1 | .traded => 2 | .receivable => 3
  | .inventory => 4 | .other => 5 | .intangible197 => 6
structure AssetOnPurchase where
  kind : TargetAssetClass
  grossValue : Nat
  qualifyingNonrecourse : Nat := 0
  sellerBasis : Nat
  deriving Repr, FromJson, ToJson
structure TargetProperties where
  property : List AssetOnPurchase
  goodwillBasis : Nat := 0
  -- Select "none" for the combined goodwill and going-concern class.
  selected : Option Nat := none
  allClassesValuesAndNoSpecialAllocationOrLossRestrictions : Bool
  deriving Repr, FromJson, ToJson
def market338 (sale : Bool) (a : AssetOnPurchase) :=
  if sale then max a.grossValue a.qualifyingNonrecourse else a.grossValue
def capacityByClass (p : TargetProperties) (sale : Bool) (k : Nat) :=
  ((p.property.filter (fun a => allocationRank a.kind == k)).map (market338 sale)).sum
def aboveClass (p : TargetProperties) (sale : Bool) (k : Nat) :=
  ((p.property.filter (fun a => allocationRank a.kind < k)).map (market338 sale)).sum
def residualValue (p : TargetProperties) (sale : Bool) (total : Rat) (a : Option AssetOnPurchase) : Rat :=
  match a with
  | none => max 0 (total-aboveClass p sale 7)
  | some item =>
    let k := allocationRank item.kind
    let pool := capacityByClass p sale k
    let remaining := max 0 (total-aboveClass p sale k)
    if item.kind == .cash then item.grossValue
    else (min (pool:Rat) remaining) * market338 sale item / pool
def basisFromPrice (p : TargetProperties) (v : DeemedPrices) (a : Option AssetOnPurchase) : Rat :=
  let actual := v.acquisitionBasis
  let hypothetical := v.hypotheticalAcquisition
  let cash := capacityByClass p false 1
  if actual ≥ hypothetical || a.any (fun b => b.kind == .cash) then residualValue p false actual a
  else if actual ≤ cash then 0
  else residualValue p false hypothetical a * (actual-cash) / (hypothetical-cash)
structure Allocation338 where
  cashExcess : Rat
  saleProceeds : Rat
  oldGainLoss : Rat
  basis : Rat
  purchaseGoodwill : Rat
  saleGoodwill : Rat
  totalGain : Rat
  deriving Repr, DecidableEq
def distributePrice (p : TargetProperties) (v : DeemedPrices) : Option Allocation338 := do
  let cash := capacityByClass p false 1
  guard (p.allClassesValuesAndNoSpecialAllocationOrLossRestrictions && cash ≤ v.aggregateSale &&
    p.selected.all (fun n => n < p.property.length) &&
    p.property.all (fun a => a.kind != .cash || (a.qualifyingNonrecourse == 0 && a.sellerBasis == a.grossValue)))
  let a := p.selected.bind (fun n => p.property[n]?)
  let received := residualValue p true v.aggregateSale a
  let gain := received-(a.map (·.sellerBasis)).getD p.goodwillBasis
  let prior := (p.property.map (·.sellerBasis)).sum+p.goodwillBasis
  return ⟨max 0 ((cash:Rat)-v.acquisitionBasis),received,gain,basisFromPrice p v a,
    basisFromPrice p v none,residualValue p true v.aggregateSale none,v.aggregateSale-prior⟩

def preferredTarget : StockOnDay :=
  let day : California.Date := ⟨2025,3,1⟩
  ⟨day,[⟨1,800,1000,false,.purchaserGroup {obtained := day}⟩,⟨2,200,250,false,.elsewhere⟩,
    ⟨3,0,750,true,.elsewhere⟩]⟩
def chargedShares : PriceOnPurchase :=
  {recentAmountRealizedBeforeCharges := 1000,sellingCosts := 100,recentBuyerCostBeforeCharges := 1000,
   capitalizedBuyerCosts := 60,deemedTaxAndOtherAdjustmentsVerified := true}
theorem preferred_shares_count_in_prices :
    threshold338 preferredTarget ∧
    (assetPrices preferredTarget chargedShares false).map (fun v => (v.aggregateSale,v.acquisitionBasis)) =
      some (1900,2060) := by decide +kernel
def priorShares : StockOnDay :=
  let day : California.Date := ⟨2025,12,31⟩
  let older := TargetInterest.purchaserGroup {obtained := ⟨2022,1,1⟩}
  ⟨day,[⟨1,80,80,false,.purchaserGroup {obtained := day}⟩,⟨2,10,10,false,older⟩,⟨3,10,10,false,older⟩]⟩
def blocksCost : PriceOnPurchase :=
  {recentAmountRealizedBeforeCharges := 800,recentBuyerCostBeforeCharges := 800,
    olderCostByBlock := [(2,40),(3,115)],deemedTaxAndOtherAdjustmentsVerified := true}
def mixedAssetPurchase : TargetProperties :=
  ⟨[⟨.cash,100,0,100⟩,⟨.other,400,0,200⟩,⟨.other,200,0,80⟩],0,some 1,true⟩
def oldSharesEffect (election : Bool) : Option (Rat × Rat × Rat × Rat) := do
  let v ← assetPrices priorShares blocksCost election
  let a ← distributePrice mixedAssetPurchase v
  return (v.nonrecentGain,v.acquisitionBasis,a.basis,a.purchaseGoodwill)
theorem nonrecent_gains_ignore_losses :
    oldSharesEffect false = some (0,955,380,285) ∧
    oldSharesEffect true = some (60,1000,400,300) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
