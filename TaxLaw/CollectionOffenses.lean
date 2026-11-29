import TaxLaw.DealerPresence
namespace TaxLaw.GoodsLaw
open Lean
-- Distinguish a requirement from the later finding of a violation.
structure Notice where
   retailer : Bool
   publicOrCustomerDirectOrIndirect : Bool
   claimsAbsorption : Bool
   claimsNoAddition : Bool
   claimsRefundAfterAddition : Bool
   deriving Repr,ToJson,FromJson
def unlawful (x : Notice) := x.retailer && x.publicOrCustomerDirectOrIndirect &&
   (x.claimsAbsorption || x.claimsNoAddition || x.claimsRefundAfterAddition)
theorem direct_or_indirect (x : Notice) (v : Bool) :
   some (unlawful x) = some v ↔ Identifies
    (x.retailer ∧ x.publicOrCustomerDirectOrIndirect ∧
     (x.claimsAbsorption ∨ x.claimsNoAddition ∨ x.claimsRefundAfterAddition)) v := by
   apply answers; simp [unlawful,and_assoc,or_assoc]
structure SalesRecord where
   collectionRequired : Bool
   taxVisibleApartFromPriceOnProofOfSale : Bool
   deriving Repr,ToJson,FromJson
def mustShow (x : SalesRecord) := (x.collectionRequired,
  x.collectionRequired && !x.taxVisibleApartFromPriceOnProofOfSale)
theorem price_and_proof (x : SalesRecord) (v : Bool × Bool) :
  some (mustShow x) = some v ↔ v.1 = x.collectionRequired ∧
   (v.2 ↔ x.collectionRequired ∧ ¬x.taxVisibleApartFromPriceOnProofOfSale) := by
   cases v; simp [mustShow]; grind
def misdemeanor (establishedViolations : List Nat) :=
    [6203,6205,6206].any establishedViolations.contains
theorem for_each_person (s : List Nat) (v : Bool) :
   some (misdemeanor s) = some v ↔ Identifies (6203 ∈ s ∨ 6205 ∈ s ∨ 6206 ∈ s) v := by
    apply answers; simp [misdemeanor]
structure Entries where
    retailerSellsForConsumptionHere : Bool
    registeredWithAgency : Bool
    allLocalAgentNamesAndAddresses : Bool
    localHousesOfficesAndPlaces : Bool
    otherRequiredInformation : Bool
    deriving Repr,ToJson,FromJson
def dealerRegister (x : Entries) :=
  if x.retailerSellsForConsumptionHere then some (x.registeredWithAgency &&
     x.allLocalAgentNamesAndAddresses && x.localHousesOfficesAndPlaces && x.otherRequiredInformation)
  else none
theorem registration_contents (x : Entries) (v : Option Bool) :
   some (dealerRegister x) = some v ↔
    (∀ a, v = some a ↔ x.retailerSellsForConsumptionHere ∧
       Identifies (x.registeredWithAgency ∧ x.allLocalAgentNamesAndAddresses ∧
       x.localHousesOfficesAndPlaces ∧ x.otherRequiredInformation) a) := by
   apply givesOption;intro a;unfold dealerRegister Identifies;grind
end TaxLaw.GoodsLaw
