import TaxLaw.InventoryAdoption

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

/-- The pretax closing cost at current-year prices in each government category.
The two index observations use the same BLS series and the same scale. -/
structure PricePool where
  category : String
  previousIndex : Nat
  currentIndex : Nat
  currentPriceCost : Nat
  deriving Repr, ToJson, FromJson

structure DollarValue where
  stock : StockPolicy
  verifiedGroupHistory : Bool
  sameEmployer52 : Bool
  revokedWithConsent : Bool
  appliedLastYear : Bool
  officialCategoriesAndPoolAssignments : Bool
  pools : List PricePool
  previousClose : Nat
  openingPools : List Nat
  stateOverride : Bool
  deriving Repr, ToJson, FromJson

def poolStock (p : DollarValue) :=
  let s := stockPolicy p.stock
  {s with simplifiedElection := (s.simplifiedElection || p.appliedLastYear) && !p.revokedWithConsent}
def poolHistory (p : DollarValue) :=
  p.verifiedGroupHistory && receiptYearsValid (poolStock p).priorReceiptsGroup
def eligiblePools (p : DollarValue) :=
  poolHistory p && Accounts.simplified (poolStock p)
def correctPrices (p : DollarValue) :=
  let ids := p.pools.map PricePool.category
  p.officialCategoriesAndPoolAssignments && !ids.isEmpty && ids.eraseDups.length == ids.length &&
    p.pools.all (fun i => !i.category.isEmpty && i.previousIndex != 0 && i.currentIndex != 0)
def rebasedPools (p : DollarValue) :=
  p.openingPools.sum == p.previousClose &&
    (!eligiblePools p || p.openingPools.length == p.pools.length)

def indexChanges (ok : Bool) (p : DollarValue) : EstimateLine :=
  taxLine ok "Closing inventory at prior-year prices by major category." ++
  p.pools.flatMap (fun i =>
    taxLine ok (i.category ++ ", index " ++ toString i.previousIndex ++ " → " ++ toString i.currentIndex) ++
    shareLine ok (i.currentPriceCost*i.previousIndex) i.currentIndex)

def pricePoolRows (p : DollarValue) : List EstimateLine :=
  let s := poolStock p
  let useMethod := eligiblePools p
  let hasHistory := poolHistory p
  let small := hasHistory && Accounts.simplified
    { s with enteredValidly := true, laterChangeAuthorizedOrCompelled := false, simplifiedElection := true }
  let start := useMethod && !p.appliedLastYear
  let stop := hasHistory && !useMethod && p.appliedLastYear
  let change := start || stop
  let retail := s.retailerRetailMethod
  let ready := useMethod && correctPrices p && (!start || rebasedPools p)
  [taxLine useMethod "Simplified dollar-value pricing elected." ++
     missingEstimate (!hasHistory) "Establish all relevant predecessors, short years and controlled-group net receipts.",
   taxLine useMethod "Index-based dollar-value pricing.",
   taxLine ready "Separate pools by major category." ++
     missingEstimate (useMethod && !ready) "Check assignments, official prices and the opening inventory.",
   numbers ready p.pools.length, indexChanges ready p,
   taxLine useMethod ((Accounts.priceIndex s).getD ""),
   taxUnless useMethod retail "Use BLS producer prices.",
   taxLine (useMethod && retail) "Use BLS consumer prices.",
   taxLine ready "Use major categories for this index.",
   taxLine (useMethod && !retail) "Two-digit industrial classifications.",
   taxLine (useMethod && retail) "General expenditure categories.",
   shareLine hasHistory (s.priorReceiptsGroup.map Interest.annual).sum (27720*s.priorReceiptsGroup.length) ++
     taxLine small "Average annual receipts are within $5 million.",
   taxLine hasHistory "Receipts test.",
   taxLine p.sameEmployer52 "Aggregate component members.",
   taxLine p.sameEmployer52 "Single employer under §52.",
   taxLine (small && Accounts.inLifo s) "May elect without consent.",
   taxLine useMethod "Election applies.",
   taxLine start "First applicable year.",
   taxUnless (p.appliedLastYear && small && Accounts.inLifo s) p.revokedWithConsent "Continue in eligible years.",
   taxLine p.revokedWithConsent "Revoked with consent.",
   taxLine (Accounts.inLifo s) "Use §472(b).",
   taxLine change "Year of change.",
   taxLine change "Reconstitute the pools.",
   taxLine start "Establish government index categories.",
   taxLine stop "Establish regular §472 pools.",
   baseLine change p.previousClose ++
     taxLine (change && rebasedPools p) "Opening value carries over exactly." ++
     missingEstimate (change && !rebasedPools p) "Reconcile the opening inventory with the prior year's close.",
   taxLine change "Use this year as the new base year.",
   taxLine change "Transition.",
   taxLine start "Election begins.",
   taxLine stop "Election ceases."]

def caPoolRows (p : DollarValue) : List EstimateLine :=
  [taxUnless true p.stateOverride "California incorporates §474 for corporations." ++
   taxLine (!p.stateOverride && eligiblePools p) ((Accounts.priceIndex (poolStock p)).getD "") ++
   indexChanges (!p.stateOverride && eligiblePools p && correctPrices p &&
     (p.appliedLastYear || rebasedPools p)) p]

def poolExample (above : Nat) : DollarValue :=
  ⟨{inventory := Accounts.lifoCase false true above},true,true,false,above>0,true,
   [⟨"32",100,108,1080⟩,⟨"34",100,90,1080⟩],2000,[900,1100],false⟩

theorem index_boundary :
    eligiblePools (poolExample 0) = true ∧ eligiblePools (poolExample 1) = false ∧
    rebasedPools (poolExample 0) = true ∧ correctPrices (poolExample 0) = true ∧
    correctPrices {poolExample 0 with pools := (poolExample 0).pools ++ (poolExample 0).pools} = false := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
