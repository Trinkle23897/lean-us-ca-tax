import TaxLaw.DispositionOfGoods
namespace TaxLaw.GoodsLaw
open Lean
open California (Date)

-- The seller and purchaser can be convicted on different dates.
structure Classification where
   retail : Bool
   storage : Bool
   useHere : Bool
   delivererAccountsFor : Option Nat
   federalConstructionIncluded : Bool
   mailSellerBy : Option Date
   mailBuyerBy : Option Date
   exceptionToSpecifiedConsumerLawBarForSeller : Bool
   deriving Repr,ToJson,DecidableEq
def delivers (q : DispositionFacts) :=
   q.deliveryToConsumerOrForRedeliveryByOwnerFormerOwnerFactorOrAgent &&
     q.sellingRetailerNotEngagedHere && retail q
def position (x : DispositionFacts) : Option Classification :=
   if !possible x || x.day.year != 2025 then none
   else some ⟨retail x,storing x,usingHere x,if delivers x then some x.consumerPrice else none,
   x.tangibleSoldForConsideration && x.federalContractorOrSubOnRealImprovementHere,
   (proved false x).map Shops.deficiencyDay,(proved true x).map Shops.deficiencyDay,
   (proved false x).isSome⟩

def Roles (q : DispositionFacts) (v : Classification) :=
   possible q ∧ q.day.year = 2025 ∧
   Identifies (RetailSale q) v.retail ∧ Identifies (Store q) v.storage ∧ Identifies (Used q) v.useHere ∧
   (v.delivererAccountsFor = if q.deliveryToConsumerOrForRedeliveryByOwnerFormerOwnerFactorOrAgent &&
      q.sellingRetailerNotEngagedHere && v.retail then some q.consumerPrice else none) ∧
   (v.federalConstructionIncluded ↔ q.tangibleSoldForConsideration ∧ q.federalContractorOrSubOnRealImprovementHere) ∧
   v.mailSellerBy = (proved false q).map Shops.deficiencyDay ∧
   v.mailBuyerBy = (proved true q).map Shops.deficiencyDay ∧
   (v.exceptionToSpecifiedConsumerLawBarForSeller ↔ (proved false q).isSome)
theorem retail_storage_and_use (x : DispositionFacts) (v : Classification) :
    position x = some v ↔ Roles x v := by
   obtain ⟨u,w⟩ := retention_distinct_from_use x
   cases v
   simp only [position,delivers,Roles,Identifies,←consumer_or_compulsory_retail,←u,←w]
   split
   · grind
   · simp only [Option.some.injEq,Classification.mk.injEq]; grind (splits := 26)
theorem separate_notice_period (buyer : Bool) (x : DispositionFacts) (d : Date)
    (cv : who buyer x = some d) (qualifies : x.day.stamp ≤ d.stamp) :
    (proved buyer x).map Shops.deficiencyDay =
     some (Procedure.months (Procedure.monthEndAfter d 1) 12) := by
   simp [proved,cv,Option.filter,qualifies,Shops.deficiencyDay]
theorem delivery_in_place_of_seller (x : DispositionFacts) (v : Classification)
    (h : position x = some v) (g : Nat) :
    v.delivererAccountsFor = some g ↔
       x.deliveryToConsumerOrForRedeliveryByOwnerFormerOwnerFactorOrAgent ∧
       x.sellingRetailerNotEngagedHere ∧ RetailSale x ∧ g = x.consumerPrice := by
   have e := (retail_storage_and_use _ _).mp h
   unfold Roles Identifies at e
   grind
end TaxLaw.GoodsLaw
