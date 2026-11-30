import TaxLaw.AgricultureAndSpecificGoods
namespace TaxLaw.SaleExemptionsLaw
open Lean
open California

inductive Utility where
 | pipedService (gasElectricWaterSteamBrineHeat : Bool) (throughMainsLinesPipes : Bool)
 | propane (deliveredBySellerForHousehold primaryResidence gasMainServed : Bool)
    (producingHarvesting : Bool) (producerOrAssistedProducerSIC : Nat)
    (deliveredIntoTank : Bool) (capacityMilliGallons : Nat)
 | water (soldToIndividualHouseholdUse : Bool) (pipedArea : Bool) (milliGallons : Nat)
 | byCogeneration (exhaustOrWasteSteamHeatOrResultantEnergy : Bool) (qualifies25134 : Bool)
 deriving Repr, ToJson, FromJson

def serviceItem (d : Date) : Utility → Products.Sector
 | .pipedService utility mains => .utility (utility && mains)
 | .propane supply main serviced produce code filled amount =>
      let began := d.stamp ≥ 20010901 && filled
      .lpg (began && supply && main && !serviced) (began && produce && Products.sicFarm code) (amount/1000)
 | .water household served amount => .water (household && !served) (amount/1000)
 | .byCogeneration covered qualifies => .utility (covered && qualifies)

def utilityRule (d : Date) : Utility → Prop
 | .pipedService utility mains => utility ∧ mains
 | .propane supply main serviced produce code filled amount =>
      d.stamp≥20010901 ∧ filled ∧ amount≥30000 ∧
       ((supply ∧ main ∧ ¬serviced) ∨ (produce ∧ 111≤code ∧ code≤291))
 | .water household served amount => household ∧ ¬served ∧ amount≥50000
 | .byCogeneration covered qualifies => covered ∧ qualifies

structure UtilitySupply where
 day : Date
 item : Utility
 cityOrCounty7284point3OrSuccessorLevy : Bool
 deriving Repr,ToJson,FromJson

def localPropaneLevy (s : UtilitySupply) :=
 match s.item with | .propane .. => s.cityOrCounty7284point3OrSuccessorLevy | _ => false

/-- Address Part 1 and the express bar on extending the LPG exemption. -/
def utilityEffect (s : UtilitySupply) :=
 if s.day.valid then
   some ((Products.sector (serviceItem s.day s.item)).effect == .exemptBoth,localPropaneLevy s)
 else none

theorem household_and_farm_supply (s : UtilitySupply) (v : Bool × Bool) :
 utilityEffect s=some v ↔
   s.day.valid ∧ (v.1 ↔ utilityRule s.day s.item) ∧ v.2=localPropaneLevy s := by
 cases v
 cases item : s.item <;>
    simp [utilityEffect,serviceItem,item,utilityRule,Products.sector,Products.on,Products.sicFarm] <;> grind

def deliveredHousehold (capacity : Nat) : UtilitySupply :=
 ⟨⟨2025,7,5⟩,.propane true true false false 0 true capacity,true⟩
end TaxLaw.SaleExemptionsLaw
