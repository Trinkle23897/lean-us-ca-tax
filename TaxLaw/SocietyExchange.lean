import TaxLaw.ExcludedArtwork
namespace TaxLaw.GoodsLaw
open Lean
structure Adoption where
    fromLocalGovernmentShelter : Bool
    formedAndOperatedPrimarilyToPreventAnimalAbuseNeglectOrExploitation : Bool
    exemptOrganization23701d : Bool
    toIndividualAsPet : Bool
    price : Nat
    relatedServicesIncludingFutureByTransferor : Nat
    deriving Repr,ToJson,FromJson
def excludingPet (x : Adoption) := if x.toIndividualAsPet && (x.fromLocalGovernmentShelter ||
     (x.formedAndOperatedPrimarilyToPreventAnimalAbuseNeglectOrExploitation && x.exemptOrganization23701d))
     then some (x.price+x.relatedServicesIncludingFutureByTransferor) else none
theorem including_services (x : Adoption) (v : Option Nat) :
    some (excludingPet x) = some v ↔ (∀ n, v = some n ↔
    (x.fromLocalGovernmentShelter ∨
     (x.exemptOrganization23701d ∧ x.formedAndOperatedPrimarilyToPreventAnimalAbuseNeglectOrExploitation)) ∧
     x.toIndividualAsPet ∧ n = x.price+x.relatedServicesIncludingFutureByTransferor) := by
   apply givesOption;intro n;simp [excludingPet];grind
deriving instance Repr,ToJson,FromJson for Shops.Zoo
inductive AnimalAct where
   | excludedTransfer | bothExempt | retailerOwes
structure ZooTransfer where
   onCitesAppendix : Option Nat
   listedEndangeredOrThreatenedByUSFWS : Bool
   seller : Shops.Zoo
   buyer : Shops.Zoo
   buyerIsRetailer : Bool
   tradeOrExchange : Bool
   storedUsedOrConsumedInCA : Bool
   deriving Repr,ToJson,FromJson
def endangered (q : ZooTransfer) := q.listedEndangeredOrThreatenedByUSFWS ||
   q.onCitesAppendix.any (fun n => 0<n && n<4)
def zoological (k : AnimalAct) (q : ZooTransfer) := endangered q &&
   match k with
   | .excludedTransfer => q.tradeOrExchange && Shops.exchange q.seller q.buyer
   | .bothExempt => Shops.society q.seller && Shops.society q.buyer
   | .retailerOwes =>
       q.buyerIsRetailer && !Shops.society q.buyer && Shops.society q.seller && q.tradeOrExchange && q.storedUsedOrConsumedInCA
def ProtectedSpecies (x : ZooTransfer) :=
    x.listedEndangeredOrThreatenedByUSFWS ∨ x.onCitesAppendix ∈ [some 1,some 2,some 3]
def NonprofitPark (z : Shops.Zoo) := z.charitableEducationScience501c3 ∨ z.governmentPark
def WildRules (q : ZooTransfer) : AnimalAct → Prop
 | .excludedTransfer => q.tradeOrExchange ∧ ((NonprofitPark q.seller ∧ NonprofitPark q.buyer) ∨
     (NonprofitPark q.seller ∧ q.buyer.memberAZA) ∨ (NonprofitPark q.buyer ∧ q.seller.memberAZA))
 | .bothExempt => NonprofitPark q.seller ∧ NonprofitPark q.buyer
 | .retailerOwes => q.storedUsedOrConsumedInCA ∧ q.tradeOrExchange ∧ NonprofitPark q.seller ∧
         ¬NonprofitPark q.buyer ∧ q.buyerIsRetailer
theorem parties_on_either_side (k : AnimalAct) (q : ZooTransfer) (v : Bool) :
    some (zoological k q) = some v ↔ Identifies (ProtectedSpecies q ∧ WildRules q k) v := by
  have species : endangered q ↔ ProtectedSpecies q := by
    cases j : q.onCitesAppendix <;> simp [endangered,ProtectedSpecies,j];grind
  apply answers
  cases k <;> simp [zoological,species,WildRules,Shops.society,Shops.exchange,NonprofitPark] <;> grind
theorem transfer_and_local_use (q : ZooTransfer)
    (t : zoological .retailerOwes q) :
    zoological .bothExempt q = false ∧ (zoological .excludedTransfer q ↔ q.buyer.memberAZA) := by
   simp [zoological,Shops.exchange] at *;grind
end TaxLaw.GoodsLaw
