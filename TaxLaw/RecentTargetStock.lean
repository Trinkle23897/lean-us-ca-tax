import TaxLaw.CorporateSharePaths
import TaxLaw.TargetPurchase

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Split related-company lots by first attribution date. Supply
-- complete paths tested after the transaction or integrated series
-- under Reg. §1.338-3(b)(3). No §318(a)(4) option path counts.
structure PurchaseSource where
  obtained : Date
  deemedFromParentElection : Bool := false
  referenceOrInheritedBasis : Bool := false
  exchangeOrOtherExcludedRecognition : Bool := false
  intoPurchaser : List (List ShareEdge) := []
  sellerCompanyValuePurchasedBP : Option Nat := none
  sellerCompanyQSPWithElection : Bool := false
  firstAttributed : Option Date := none
  deriving Repr, ToJson, FromJson
def related338 (x : PurchaseSource) :=
  x.intoPurchaser.any (fun path => (pathFraction318 .purchase338 .direct path).1 != 0)
def relatedBuyout (x : PurchaseSource) :=
  related338 x && x.sellerCompanyValuePurchasedBP.any (· ≥ 5000)
def qualifyingBasis338 (x : PurchaseSource) :=
  !x.referenceOrInheritedBasis || (relatedBuyout x && x.sellerCompanyQSPWithElection)
def purchased338 (x : PurchaseSource) :=
  x.deemedFromParentElection || (qualifyingBasis338 x && !x.exchangeOrOtherExcludedRecognition &&
    (!related338 x || relatedBuyout x))
def datePurchased338 (x : PurchaseSource) :=
  if x.deemedFromParentElection || !relatedBuyout x then x.obtained else x.firstAttributed.getD x.obtained
def validPurchaseSource (d : Date) (x : PurchaseSource) :=
  x.obtained.valid && x.obtained.stamp ≤ d.stamp &&
    x.intoPurchaser.all (fun path => !path.isEmpty && path.all validEdge318) &&
    x.sellerCompanyValuePurchasedBP.all (· ≤ 10000) &&
    x.firstAttributed.all (fun t => t.valid && t.stamp ≤ x.obtained.stamp) &&
    (!relatedBuyout x || x.deemedFromParentElection || x.firstAttributed.isSome) &&
    (ISO.afterMonths (datePurchased338 x) 12).valid
def recentOn338 (d : Date) (x : PurchaseSource) :=
  Reorg.inWindow d ⟨datePurchased338 x,0,0,purchased338 x⟩

-- Record only live blocks and actual redemptions. The latter may
-- enter the §1504 denominator but never the purchase-price fraction.
inductive TargetInterest where
  | elsewhere
  | purchaserGroup (source : PurchaseSource)
  | redeemed (on : Date) (buyerOrRelated : Bool) (hypotheticalRelatedBuy : Option PurchaseSource)
  deriving Repr, FromJson, ToJson
structure TargetBlock where
  id : Nat
  votes : Nat
  value : Nat
  preferred1504a4 : Bool
  interest : TargetInterest
  deriving Repr, FromJson, ToJson
structure StockOnDay where
  day : Date
  stock : List TargetBlock
  deriving Repr, ToJson, FromJson
def validTargetInterest (d : Date) : TargetInterest → Bool
  | .elsewhere => true
  | .purchaserGroup s => validPurchaseSource d s
  | .redeemed on _ exception =>
      on.valid && on.stamp ≤ d.stamp && (ISO.afterMonths on 12).valid &&
        exception.all (fun s => validPurchaseSource on s && s.obtained.stamp == on.stamp)
def buyerBlock (b : TargetBlock) : Option PurchaseSource :=
  match b.interest with | .purchaserGroup s => some s | _ => none
def outstanding338 (b : TargetBlock) :=
  match b.interest with | .redeemed .. => false | _ => true
def irreducibleShares (d : Date) (b : TargetBlock) :=
  match b.interest with
  | .redeemed on retained hypothetical =>
    retained && Reorg.inWindow d ⟨on,0,0,true⟩ &&
      !hypothetical.any (fun t => relatedBuyout t && recentOn338 d t)
  | _ => true
def measuredTarget (t : StockOnDay) :=
  t.stock.filter (fun b => !b.preferred1504a4 && irreducibleShares t.day b)
def boughtInYear (d : Date) (b : TargetBlock) := (buyerBlock b).any (recentOn338 d)
def countsForTarget (t : StockOnDay) (f : TargetBlock → Nat) :=
  let first := measuredTarget t
  let total := (first.map f).sum
  let purchased := ((first.filter (boughtInYear t.day)).map f).sum
  total != 0 && purchased*5 ≥ total*4
def threshold338 (t : StockOnDay) :=
  countsForTarget t (·.value) && countsForTarget t (·.votes)
def validTargetStock (t : StockOnDay) :=
  let ids := t.stock.map (·.id)
  t.day.valid && !ids.isEmpty && ids.eraseDups.length == ids.length &&
    t.stock.all (fun b => b.value > 0 && (!b.preferred1504a4 || b.votes == 0) &&
      validTargetInterest t.day b.interest)
def firstTargetDay (snapshots : List StockOnDay) : Option StockOnDay :=
  (snapshots.filter threshold338).foldl (fun (best : Option StockOnDay) t =>
    if best.any (fun b => b.day.stamp ≤ t.day.stamp) then best else some t) none
def purchasePeriod338 (t : StockOnDay) : Date :=
  let qualifying := (measuredTarget t).filter (boughtInYear t.day)
  (qualifying.filterMap buyerBlock).foldl (fun d b =>
    let first := datePurchased338 b
    if first.stamp < d.stamp then first else d) t.day
def newest338 (t : StockOnDay) (b : TargetBlock) :=
  boughtInYear t.day b && (buyerBlock b).any
    (fun s => (purchasePeriod338 t).stamp ≤ (datePurchased338 s).stamp)
def older338 (t : StockOnDay) (b : TargetBlock) := (buyerBlock b).isSome && !newest338 t b
def liveValue338 (t : StockOnDay) := ((t.stock.filter outstanding338).map (·.value)).sum
def newValue338 (t : StockOnDay) := ((t.stock.filter (newest338 t)).map (·.value)).sum
def oldValue338 (t : StockOnDay) := ((t.stock.filter (older338 t)).map (·.value)).sum

-- Reg. §1.338-3(b)(5), example 2. Redemption alone can
-- cause an earlier 60-share purchase to become a QSP.
def redemptionTarget (linked : Bool) : List StockOnDay :=
  let first : Date := ⟨2025,1,1⟩
  let redeemed : Date := ⟨2025,7,1⟩
  let a : TargetBlock := ⟨1,60,60,false,.purchaserGroup {obtained := first}⟩
  let b : TargetBlock := ⟨2,25,25,false,.elsewhere⟩
  let c : TargetBlock := ⟨3,15,15,false,.elsewhere⟩
  [⟨first,[a,b,c]⟩,⟨redeemed,[a,{b with interest := .redeemed redeemed linked none},c]⟩]
theorem redemption_itself_can_qualify :
    (redemptionTarget false).all validTargetStock ∧
    (firstTargetDay (redemptionTarget false)).map (fun s => s.day.stamp) = some 20250701 ∧
    (firstTargetDay (redemptionTarget true)).isNone := by decide +kernel
def fromRelatedCorporateSeller (value : Nat) : PurchaseSource :=
  {obtained := ⟨2025,12,1⟩,intoPurchaser := [[.via (.fromCorporation 3 4)]],
   sellerCompanyValuePurchasedBP := some value,firstAttributed := some ⟨2024,12,1⟩}
theorem related_seller_purchase_and_age :
    let v := fromRelatedCorporateSeller 5000
    !purchased338 (fromRelatedCorporateSeller 4999) ∧ purchased338 v ∧
    !recentOn338 v.obtained v ∧ recentOn338 v.obtained {v with firstAttributed := some ⟨2024,12,2⟩} ∧
    !purchased338 {v with referenceOrInheritedBasis := true} ∧
    purchased338 {v with referenceOrInheritedBasis := true,sellerCompanyQSPWithElection := true} ∧
    purchased338 {obtained := v.obtained,intoPurchaser := [[.via .option]]} := by decide +kernel
end TaxLaw.CorporateEarningsLaw
