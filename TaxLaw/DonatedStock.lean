import TaxLaw.LoanExempt
namespace TaxLaw.Shops
open Lean California.Sales
inductive Disposal where
  | fundSale (department : Rescue) (receiptsCents : Nat)
  | laterGift (donee : Donate)
  deriving ToJson, FromJson, Repr
structure Funding where
  on : Date
  atBothSteps : Location
  costCents : Nat
  useOfProperty : Disposal
  ordinaryMerchandiseSingleRateInitiallyForResaleUnlessVolunteerNoOtherExemption : Bool
  deriving ToJson, FromJson, Repr
structure DistinctSales where
  consumerPurchaseCents : Nat
  retailStageCents : Nat
  useAtGiftCents : Nat
  deriving ToJson, Repr, DecidableEq
def atStage (rate cost : Nat) : Disposal → DistinctSales
  | .fundSale agency money =>
    if volunteer agency then ⟨gross cost 0 rate,0,0⟩ else ⟨0,gross money 0 rate,0⟩
  | .laterGift d => ⟨0,0,if eligibleDonee d then 0 else gross cost 0 rate⟩
def fund (q : Funding) : Except String DistinctSales := do
  if !q.ordinaryMerchandiseSingleRateInitiallyForResaleUnlessVolunteerNoOtherExemption then
    throw "Confirm who consumed the goods, purchase and later use, certificate and both jurisdictions."
  if let .fundSale f _ := q.useOfProperty then
    if f.year != q.on.year then throw "Wrong receipts-test years"
  let some rate := locationRate q.on q.atBothSteps | throw "Resolve place and rate."
  return atStage rate q.costCents q.useOfProperty
def sellClothing (second : Nat) : Funding :=
  ⟨⟨2025,11,1⟩,.verifiedCity "Los Angeles" "Los Angeles",300000,
    .fundSale ⟨2025,true,false,true,100000,second⟩ 900000,true⟩
def museumGift (display : Bool) : Funding :=
  {sellClothing 0 with useOfProperty := .laterGift ⟨true,true,true,display⟩}
theorem one_retail_stage (rate cost : Nat) (q : Disposal) :
    let t := atStage rate cost q
    (t.consumerPurchaseCents = 0 ∨ t.retailStageCents = 0) ∧
    (t.useAtGiftCents = 0 ∨ t.consumerPurchaseCents+t.retailStageCents = 0) := by
  cases q <;> simp [atStage] <;> grind
end TaxLaw.Shops
