import TaxLaw.CheckCorporateRetailSitus

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open GoodsLaw (Label Purpose)
open California (Date)

structure Exchange where
  property : Goods
  day : Date
  physicalLocationWhenTransferred : GoodsLaw.Place
  consideration : Bool
  grounds : List Leases.Event
  auctionTerms : Option GoodsLaw.Auction
  chemicalToiletLease : Bool
  deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery : Bool
  sellingRetailerNotDoingBusinessHere : Bool
  retailPriceCents : Nat
  forResaleAsTangibleInOrdinaryBusiness : Bool
  contractorOrSubcontractorToUSForRealImprovementInCA : Bool
  claims : GoodsLaw.Allegations
  activity : GoodsLaw.Utilization
  deriving Repr, ToJson, FromJson

def inAuction (x : GoodsLaw.Auction) :=
  x.soldGoodsToSuccessfulBidder && (x.understandingAtSaleOfNoDelivery || x.understandingAtSaleOfRepayment)

def conveyance (purchase : Bool) (x : Exchange) :=
  tpp x.property && (x.chemicalToiletLease || (!purchase && x.auctionTerms.any inAuction) ||
    (x.consideration && x.grounds.any (fun e => Leases.includesBy purchase ⟨true,e⟩)))

def Conveyance (purchase : Bool) (x : Exchange) :=
  Physical x.property ∧
  ((x.consideration ∧ ∃ e ∈ x.grounds, GoodsLaw.Ground purchase e) ∨
    (¬purchase ∧ ∃ a, x.auctionTerms = some a ∧ a.soldGoodsToSuccessfulBidder ∧
       (a.understandingAtSaleOfRepayment ∨ a.understandingAtSaleOfNoDelivery)) ∨
    x.chemicalToiletLease)

theorem transfer_or_lease (p : Bool) (x : Exchange) : conveyance p x ↔ Conveyance p x := by
  cases h : x.auctionTerms <;> simp [conveyance,Conveyance,fixtures_and_lines,GoodsLaw.each_ground,h,inAuction] <;> grind

def factsFor (p : Bool) (x : Exchange) : GoodsLaw.DispositionFacts :=
  ⟨x.day,conveyance p x,x.deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery,
   x.sellingRetailerNotDoingBusinessHere,x.retailPriceCents,x.forResaleAsTangibleInOrdinaryBusiness,
   x.contractorOrSubcontractorToUSForRealImprovementInCA,x.claims,x.activity⟩

def tradeDates (x : Exchange) := GoodsLaw.possible (factsFor false x)
def convicted (p : Bool) (x : Exchange) := GoodsLaw.proved p (factsFor p x)

def Counterfeit (p : Bool) (x : Exchange) :=
  Conveyance p x ∧ x.claims.onGoodsOrConnected ≠ .other ∧
  ∃ date, (if p then x.claims.purchaserConvictedOfQualifyingOffense else
    x.claims.sellerConvictedOfQualifyingOffense) = some date ∧ x.day.stamp ≤ date.stamp

theorem labelled_purchase_or_sale (p : Bool) (x : Exchange) :
    GoodsLaw.SpecialCase p (factsFor p x) ↔ Counterfeit p x := by
  simp [GoodsLaw.SpecialCase,GoodsLaw.who,factsFor,Counterfeit,transfer_or_lease]

def soldAtRetail (x : Exchange) := GoodsLaw.retail (factsFor false x)

def Retail (x : Exchange) :=
  Counterfeit false x ∨
   (Conveyance false x ∧
    (x.contractorOrSubcontractorToUSForRealImprovementInCA ∨ ¬x.forResaleAsTangibleInOrdinaryBusiness))

theorem disposing_of_goods (x : Exchange) : soldAtRetail x ↔ Retail x := by
  unfold soldAtRetail Retail
  rw [GoodsLaw.consumer_or_compulsory_retail,GoodsLaw.RetailSale,labelled_purchase_or_sale]
  simp [factsFor,transfer_or_lease]

def held (x : Exchange) := tpp x.property && GoodsLaw.storing (factsFor true x)
def used (x : Exchange) := tpp x.property && GoodsLaw.usingHere (factsFor true x)

def Held (x : Exchange) :=
  Physical x.property ∧ (Counterfeit true x ∨ (x.activity.purchasedFromRetailer ∧ x.activity.retainedHere ∧
    ¬x.activity.forSaleRegularCourse ∧ ¬GoodsLaw.Exported x.activity))

def Used (x : Exchange) :=
  Physical x.property ∧ (Counterfeit true x ∨ (¬GoodsLaw.Exported x.activity ∧
    ¬x.activity.actualSaleInRegularCourse ∧
    (x.activity.ownerActsOnRightHere ∨ x.activity.lesseeHasPossessionOrExercisesRightHere)))

theorem ownership_or_possession (x : Exchange) : (held x ↔ Held x) ∧ (used x ↔ Used x) := by
  have h := GoodsLaw.retention_distinct_from_use (factsFor true x)
  simp only [held,used,Held,Used,Bool.and_eq_true,fixtures_and_lines,h.1,h.2,GoodsLaw.Store,GoodsLaw.Used,
    labelled_purchase_or_sale]
  exact ⟨Iff.rfl,Iff.rfl⟩

def transferorLiable (x : Exchange) :=
  x.deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery &&
     x.sellingRetailerNotDoingBusinessHere && soldAtRetail x

def Delivery (x : Exchange) :=
  Retail x ∧ x.deliveryByOwnerFormerOwnerFactorOrAgentToConsumerOrForRedelivery ∧
     x.sellingRetailerNotDoingBusinessHere

theorem charge_deliverer (x : Exchange) : transferorLiable x ↔ Delivery x := by
  simp [transferorLiable,Delivery,disposing_of_goods]
  grind

def classifications (x : Exchange) : GoodsLaw.Classification :=
  ⟨soldAtRetail x,held x,used x,if transferorLiable x then some x.retailPriceCents else none,
    conveyance false x && x.contractorOrSubcontractorToUSForRealImprovementInCA,
    (convicted false x).map Shops.deficiencyDay,(convicted true x).map Shops.deficiencyDay,
    (convicted false x).isSome⟩

def TaxClasses (x : Exchange) (v : GoodsLaw.Classification) :=
  (v.retail ↔ Retail x) ∧ (v.storage ↔ Held x) ∧ (v.useHere ↔ Used x) ∧
  ((Delivery x ∧ v.delivererAccountsFor = some x.retailPriceCents) ∨
   (¬Delivery x ∧ v.delivererAccountsFor = none)) ∧
  (v.federalConstructionIncluded ↔ Conveyance false x ∧ x.contractorOrSubcontractorToUSForRealImprovementInCA) ∧
  v.mailSellerBy = (convicted false x).map (fun d => Procedure.months (Procedure.monthEndAfter d 1) 12) ∧
  v.mailBuyerBy = (convicted true x).map (fun d => Procedure.months (Procedure.monthEndAfter d 1) 12) ∧
  (v.exceptionToSpecifiedConsumerLawBarForSeller ↔ (convicted false x).isSome)

theorem roles_and_deadlines (x : Exchange) (v : GoodsLaw.Classification) :
    classifications x = v ↔ TaxClasses x v := by
  have h := ownership_or_possession x
  simp only [TaxClasses, ← disposing_of_goods, ←h.1, ←h.2, ←charge_deliverer, ←transfer_or_lease]
  cases v
  have day : Shops.deficiencyDay = fun d => Procedure.months (Procedure.monthEndAfter d 1) 12 := rfl
  simp [classifications,day]
  grind (splits := 28)

def taxesOnExchange (x : Exchange) :=
  requireFacts (tradeDates x) tradeGap (.ordinary (classifications x))

def LawExchange (x : Exchange) (y : Outcome GoodsLaw.Classification) :=
  Supported (tradeDates x) tradeGap (Determination True False (TaxClasses x) y) y

theorem transaction_roles (x : Exchange) (y : Outcome GoodsLaw.Classification) :
    taxesOnExchange x = y ↔ LawExchange x y := by
  apply supported Iff.rfl
  cases y <;> simp [Determination,roles_and_deadlines]

def bookstore : Exchange :=
  ⟨volume,⟨2025,2,20⟩,⟨true,false⟩,true,[.titleExchangeBarter],none,false,false,false,3200,false,false,
   ⟨.other,none,none⟩,⟨.elseWhere,true,true,true,false,false,false⟩⟩

def disputedTransfer : Exchange :=
  {bookstore with
    forResaleAsTangibleInOrdinaryBusiness := true
    claims := ⟨.illicit2318,some bookstore.day,some ⟨2025,2,19⟩⟩
    activity := ⟨.forLaterTransportSolelyOutside,true,true,true,false,true,false⟩}

def retailClassification : Rule := rule LawExchange taxesOnExchange transaction_roles disputedTransfer

theorem seller_and_purchaser_distinguished :
    (classifications disputedTransfer).retail ∧ ¬(classifications disputedTransfer).storage ∧
    (classifications disputedTransfer).mailSellerBy = some ⟨2026,3,31⟩ ∧
    (classifications disputedTransfer).mailBuyerBy = none := by decide +kernel

end TaxLaw.CheckCorporate
