import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products
inductive PackingAid where
 | iceOrDryIce | carbonDioxide (inFinalPackage : Bool)
 | atmosphereEnclosure (returnable : Bool)
 deriving Repr, ToJson, FromJson

structure PackedFreight where
 packingAndShipmentOfHumanFood : Bool
 commercialCommonContractOrProprietaryCarrier : Bool
 fruitOrVegetables : Bool
 aid : PackingAid
 deriving Repr, ToJson, FromJson

def freightTerms (x : PackedFreight) : Terms :=
 let route := x.packingAndShipmentOfHumanFood && x.commercialCommonContractOrProprietaryCarrier
 match x.aid with
 | .iceOrDryIce => claim "6359.7" route
 | .carbonDioxide finalPacking => claim "6359.8" (route && x.fruitOrVegetables) finalPacking
 | .atmosphereEnclosure reused => claim "6359.8" (route && x.fruitOrVegetables) reused

def packingRelief (n : String) (x : PackedFreight) := byNumber n (freightTerms x).classify

theorem incidental_relief (n : String) (x : PackedFreight) (v : Effect) :
 packingRelief n x=some v ↔ entitlement (freightTerms x) n v := authorized_effect ..

theorem human_food_packing (k : String) (x : PackedFreight) :
 packingRelief k x = some .exemptBoth ↔
 x.packingAndShipmentOfHumanFood ∧ x.commercialCommonContractOrProprietaryCarrier ∧
    ((k="6359.7" ∧ x.aid = .iceOrDryIce) ∨
     (k="6359.8" ∧ x.fruitOrVegetables ∧
       (x.aid = .carbonDioxide false ∨ x.aid = .atmosphereEnclosure false))) := by
 rw [incidental_relief]
 cases h : x.aid <;> simp [entitlement,freightTerms,claim,h] <;> grind

structure PersonalItem where
 date : California.Date
 article : Retail.Hygiene
 deriving Repr, ToJson, FromJson

def diaper : Retail.Hygiene → Bool
 | .diapers _ => true
 | _ => false

def hygieneRule (children : Bool) (q : PersonalItem) :=
 if q.date.valid && children == diaper q.article
 then some (Retail.hygieneExempt q.date.stamp q.article) else none

theorem family_goods (c : Bool) (x : PersonalItem) (b : Bool) :
 hygieneRule c x=some b ↔ x.date.valid ∧ c=diaper x.article ∧
    (b ↔ 20200101≤x.date.stamp ∧
      (x.article = .diapers true ∨ x.article = .tampon ∨ x.article = .sponge ∨
       x.article = .cup ∨ x.article = .napkin true true)) := by
 rw [← Retail.hygiene_scope];simp [hygieneRule];grind

def needed (x : Retail.Hygiene) : PersonalItem := ⟨⟨2025,7,1⟩,x⟩
end TaxLaw.SaleExemptionsLaw
