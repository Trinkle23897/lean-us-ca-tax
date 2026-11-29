import TaxLaw.ProfessionalConsumers
namespace TaxLaw.GoodsLaw
open Lean
inductive FabricWork where
 | waterDetergentVaporOrSteamGarmentCleaning
 | solventDryCleaningOrRenovation
 | colorAnilineMordantOrAcid (waterSolubleOrDispersibleUnmodifiedDye : Bool)
      (cottonOrSpecifiedRayonOtherThanApparel : Bool)
 | spotWithoutImmersion | pressOrRestore | alter | other
 deriving Repr,DecidableEq,ToJson,FromJson
structure Services where
    item : FabricWork
    charge : Nat
    deriving Repr,ToJson,FromJson
def isCleaningOrDyeing : FabricWork → Bool
 | .waterDetergentVaporOrSteamGarmentCleaning | .solventDryCleaningOrRenovation => true
 | .colorAnilineMordantOrAcid s t => !(s && t)
 | _ => false
def DyeOrClean (k : FabricWork) :=
  k = .waterDetergentVaporOrSteamGarmentCleaning ∨ k = .solventDryCleaningOrRenovation ∨
   ∃ a b, k = .colorAnilineMordantOrAcid a b ∧ (¬a ∨ ¬b)
theorem qualifying_process (k : FabricWork) : isCleaningOrDyeing k ↔ DyeOrClean k := by
    cases k <;> simp [isCleaningOrDyeing,DyeOrClean];grind
def turnover (charges : List Services) := (charges.map Services.charge).sum
def alterations (xs : List Services) := turnover (xs.filter fun s => s.item == .alter)
def cleaning (xs : List Services) := turnover (xs.filter fun s => isCleaningOrDyeing s.item)
structure Cleaner where
   asPickupAndDeliveryPoint : Bool
   spotAndPressButNoCleaningOnSite : Bool
   plantCleansOrDyesOnSite : Bool
   previousCalendar : List Services
   applicableCleaningPeriod : List Services
   completeReceiptsForBothTests : Bool
   propertyUsedOrFurnishedInAlteringClothing : Bool
   otherRetailTPPSales : Nat
   deriving Repr,ToJson,FromJson
structure CleaningResult where
  consumerAsToAlterationsSalesTaxInapplicable : Bool
  taxableAsRetailerOnOtherRegularSales : Nat
  deriving Repr,ToJson,DecidableEq
def hasTurnover (x : Cleaner) :=
  x.completeReceiptsForBothTests && 0 < turnover x.previousCalendar && 0 < turnover x.applicableCleaningPeriod
def tailor (x : Cleaner) : Option CleaningResult :=
  if hasTurnover x then some
     ⟨x.propertyUsedOrFurnishedInAlteringClothing &&
         (x.asPickupAndDeliveryPoint || x.spotAndPressButNoCleaningOnSite || x.plantCleansOrDyesOnSite) &&
          5*alterations x.previousCalendar ≤ turnover x.previousCalendar &&
          3*turnover x.applicableCleaningPeriod ≤ 4*cleaning x.applicableCleaningPeriod,
       x.otherRetailTPPSales⟩ else none
def MixedShop (x : Cleaner) (z : CleaningResult) :=
  hasTurnover x ∧ z.taxableAsRetailerOnOtherRegularSales = x.otherRetailTPPSales ∧
   (z.consumerAsToAlterationsSalesTaxInapplicable ↔ x.propertyUsedOrFurnishedInAlteringClothing ∧
    (x.asPickupAndDeliveryPoint ∨ x.spotAndPressButNoCleaningOnSite ∨ x.plantCleansOrDyesOnSite) ∧
    100*alterations x.previousCalendar ≤ 20*turnover x.previousCalendar ∧
    100*cleaning x.applicableCleaningPeriod ≥ 75*turnover x.applicableCleaningPeriod)
theorem alteration_and_other_sales (x : Cleaner) (v : CleaningResult) :
    tailor x = some v ↔ MixedShop x v := by
  have a (i j : Nat) : 100*i ≤ 20*j ↔ 5*i ≤ j := by omega
  have b (i j : Nat) : 75*j ≤ 100*i ↔ 3*j ≤ 4*i := by omega
  obtain ⟨u,k⟩ := v;cases u <;> simp [MixedShop,tailor,a,b,or_assoc,and_assoc] <;> grind
end TaxLaw.GoodsLaw
