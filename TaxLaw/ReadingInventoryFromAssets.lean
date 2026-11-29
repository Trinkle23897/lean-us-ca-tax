import TaxLaw.BelowMarketInterest
import TaxLaw.AssetsOfAPartner
namespace TaxLaw.AssetCharacterLaw
open Lean
open PropertyPartnerLaw (Inventory)
/-- One ordinary property. No elections or special dispositions
    overriding §§1221 and 1231, no deemed dispositions. Test as
    held by the firm and as if held by the partner, separately. -/
structure InBothHands where
 firm : Assets.Asset
 longInFirm : Bool
 partner : Assets.Asset
 longWithPartner : Bool
 simpleAndNoFurtherExceptions : Bool
 deriving Repr,FromJson,ToJson
def known (x : InBothHands) :=
 x.simpleAndNoFurtherExceptions && x.firm.heldByTaxpayer && x.partner.heldByTaxpayer &&
 !x.firm.electOnSaleOfMusic && !x.partner.electOnSaleOfMusic

def into751 (ca : Bool) (x : InBothHands) (a b : Bool) : Inventory :=
 ⟨x.firm.inventoryOrOrdinaryCustomerSale,
  !a && !tradeAsset ca (x.firm,x.longInFirm),false,
  x.partner.inventoryOrOrdinaryCustomerSale || (!b && !tradeAsset ca (x.partner,x.longWithPartner))⟩
def observe (ca : Bool) (x : InBothHands) : Option Inventory := do
 if !known x then none else
   let a ← general ca x.firm
   let b ← general ca x.partner
   some (into751 ca x a b)
def counts (ca : Bool) (x : InBothHands) :=
 (observe ca x).bind (PropertyPartnerLaw.classify ca)
def Derivation (ca : Bool) (x : InBothHands) (v : Bool) :=
 known x ∧ ∃ a b, general ca x.firm=some a ∧ general ca x.partner=some b ∧
   PropertyPartnerLaw.classify ca (into751 ca x a b)=some v

theorem checked_twice (ca : Bool) (x : InBothHands) (v : Bool) :
 counts ca x=some v ↔ Derivation ca x v := by
 cases h:known x
 · simp [counts,observe,h,Derivation]
 · simp [counts,observe,h,Derivation,Option.bind_eq_some_iff];grind
def designed : InBothHands := ⟨design,true,design,true,true⟩
def holderOnly := {designed with partner:={design with inventoryOrOrdinaryCustomerSale:=true}}
theorem relation_to_751 :
 counts false designed=some true ∧ counts true designed=some false ∧
     counts true holderOnly=none := by decide +kernel
end TaxLaw.AssetCharacterLaw
