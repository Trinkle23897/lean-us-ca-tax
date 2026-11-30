import TaxLaw.DatedCaliforniaFuelRates
import TaxLaw.FuelClassification
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive LiquidIdentity where
  | kerosene | gasoline | lpg | naturalGas | alcohol | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure DieselDefinition where
  day : Date
  liquid : LiquidIdentity
  commonlyOrCommerciallyKnownOrSoldAsSuitable : Bool
  practicalAndCommercialFitnessWithoutProcessingOrBlending : Bool
  onlyPossibleOrRareUse : Bool
  mixtureOfTaxedDieselAndUntaxedLiquid : Bool
  untaxedComponentDieselDyedUnderEPAorIRS : Bool
  outsideBulkTransferSystem : Bool
  soldDeliveredOrRepresentedAsDiesel : Bool
  deriving Repr, ToJson, FromJson
def dieselPeriod (q : DieselDefinition) := q.day.valid && q.day.stamp ≥ 20070101
def definedDiesel (q : DieselDefinition) :=
  q.liquid == .other && (q.commonlyOrCommerciallyKnownOrSoldAsSuitable ||
    (q.practicalAndCommercialFitnessWithoutProcessingOrBlending && !q.onlyPossibleOrRareUse))
def blendedDiesel (q : DieselDefinition) :=
  (q.mixtureOfTaxedDieselAndUntaxedLiquid && !q.untaxedComponentDieselDyedUnderEPAorIRS) ||
    FuelSale.converted (!definedDiesel q) q.outsideBulkTransferSystem q.soldDeliveredOrRepresentedAsDiesel
def dieselDefinitionRows (src : String) (q : DieselDefinition) : Plan Effect :=
  let applies := dieselPeriod q
  let definition := if src == "60022" then [
    directRow (applies && definedDiesel q) "Qualifies as diesel fuel.",
    directRow (applies && q.onlyPossibleOrRareUse) "Possible or rare use alone does not establish commercial and practical fitness.",
    directRow (applies && q.liquid != .other) "This liquid is expressly excluded from diesel fuel."]
    else [directRow (applies && blendedDiesel q) "The mixture or conversion qualifies as blended diesel fuel."]
  ⟨src,definition ++ [directRow applies "Definition operative from January 1, 2007."]⟩
def dieselDefinitionCase (blend : Bool) : DieselDefinition :=
  ⟨⟨2025,8,1⟩,if blend then .kerosene else .other,!blend,!blend,false,blend,false,true,false⟩
theorem liquid_exclusions_and_conversion :
    let q := dieselDefinitionCase true
    !definedDiesel q ∧ blendedDiesel q ∧ !blendedDiesel {q with untaxedComponentDieselDyedUnderEPAorIRS := true} ∧
    blendedDiesel {q with mixtureOfTaxedDieselAndUntaxedLiquid := false, soldDeliveredOrRepresentedAsDiesel := true} := by decide +kernel

structure FuelConveyance where
  inTerminal : Bool
  titlePasses : Bool
  moneyPropertyOrServices : Bool
  inventoryPositionTransferred : Bool
  buyerIsPositionHolder : Bool
  deriving Repr, ToJson, FromJson
def fuelTitleSale (q : FuelConveyance) :=
  FuelSale.conveyance (if q.inTerminal then .terminal else .other)
    (q.titlePasses && q.moneyPropertyOrServices) (q.inventoryPositionTransferred && q.buyerIsPositionHolder)
def conveyanceRows (src : String) (q : FuelConveyance) : Plan Effect :=
  let sale := fuelTitleSale q
  ⟨src,[directRow sale "Sale of fuel under this part.",
    directRow (sale && !q.inTerminal) "Title transferred for consideration outside the terminal.",
    directRow (sale && q.inTerminal) "Buyer took over the inventory position in the terminal."]⟩
def saleInTerminalCase : FuelConveyance := ⟨true,false,false,true,true⟩
theorem terminal_position_controls :
    fuelTitleSale saleInTerminalCase ∧ !fuelTitleSale ⟨true,true,true,true,false⟩ ∧
    fuelTitleSale ⟨false,true,true,false,false⟩ := by decide +kernel

structure FuelDelivery where
  day : Date
  product : ExciseLiquid
  milliGallons : Nat
  sold : Bool
  deliveredOrCausedTankDeliveryToMatchingHighwayVehicle : Bool
  controlsMatchingHighwayVehicle : Bool
  qualifiedHighwayOperator : Bool
  containsDyeAsDiesel : Bool
  taxImposedPart2 : Bool
  taxImposedPart3 : Bool
  taxImposedPart31 : Bool
  part2TaxOnlyAircraftJetChapter : Bool
  matchingFuelRefundAllowed : Bool
  deriving Repr, ToJson, FromJson
def noLiquidTax (q : FuelDelivery) :=
  !q.taxImposedPart2 && !q.taxImposedPart3 && !q.taxImposedPart31
def jetOnly (q : FuelDelivery) := q.part2TaxOnlyAircraftJetChapter && !q.taxImposedPart3 && !q.taxImposedPart31
def deliveryTerms (q : FuelDelivery) : FuelSale.Backup :=
  ⟨q.deliveredOrCausedTankDeliveryToMatchingHighwayVehicle,q.sold,
    q.containsDyeAsDiesel,noLiquidTax q,jetOnly q,q.matchingFuelRefundAllowed⟩
def liableFueler (q : FuelDelivery) :=
  let d := q.product == .diesel
  let b := deliveryTerms q
  FuelSale.dieselFueler (d && q.qualifiedHighwayOperator) q.controlsMatchingHighwayVehicle
    b.highwayTankDelivery (q.sold && q.matchingFuelRefundAllowed)
    (q.sold && b.highwayTankDelivery && (noLiquidTax q || (d && q.containsDyeAsDiesel)))
def highwayFuelerRows (src : String) (q : FuelDelivery) : Plan Effect :=
  let diesel := src == "60034"
  let matchPart := (q.product == .diesel) == diesel
  let tank := q.deliveredOrCausedTankDeliveryToMatchingHighwayVehicle
  let sale := q.sold && (q.matchingFuelRefundAllowed || (tank && (noLiquidTax q || (diesel && q.containsDyeAsDiesel))))
  ⟨src,[directRow (matchPart && liableFueler q) "Included as a highway vehicle operator/fueler.",
    directRow (matchPart && q.controlsMatchingHighwayVehicle && tank && !(diesel && q.qualifiedHighwayOperator))
      "Vehicle control and delivery into a highway vehicle tank.",
    directRow (matchPart && sale) "Qualifying fuel sale or sale and tank delivery."]⟩
def backupApplies (q : FuelDelivery) := FuelSale.anyBackup (q.product == .diesel) (deliveryTerms q)
def backupFuelRows (src : String) (q : FuelDelivery) : Plan FuelEffect :=
  let diesel := src == "60058"
  let active := (q.product == .diesel) == diesel
  let b := deliveryTerms q
  let r := FuelSale.backup diesel b
  let tank := active && b.highwayTankDelivery
  let first := [
    fuelTaxRow (active && backupApplies q) q.milliGallons (standardFuelRate q.product q.day),
    fuelTerm (active && r.1) "Backup tax applies to delivery into the fuel tank."]
  let dyed := if diesel then [fuelTerm (tank && b.dyedDiesel) "Dyed diesel fuel."] else []
  let sale := [fuelTerm (tank && b.refundAllowed) "Refund already allowed.",
    fuelTerm (tank && (b.liquidOtherwiseUntaxed || (diesel && b.jetChapterOnly))) "Untaxed liquid within the cross-part rule.",
    fuelTerm (active && r.2.1) "Backup tax applies to sale of refunded fuel.",
    fuelTerm (active && r.2.2) "Backup tax applies to the sale and tank delivery."]
  let jet := if diesel then [fuelTerm (active && b.jetChapterOnly)
    "For this section alone, treat Chapter 2.5 jet fuel tax as no Part 2 tax."] else []
  ⟨src,first ++ dyed ++ sale ++ jet⟩
def deliveryExample (diesel : Bool) : FuelDelivery :=
  ⟨⟨2025,7,1⟩,if diesel then .diesel else .motor,500000,true,true,false,false,diesel,false,false,false,false,false⟩
theorem operator_and_backup_are_distinct :
    let q := {deliveryExample true with qualifiedHighwayOperator := true}
    liableFueler q ∧ backupApplies q ∧
    !liableFueler {q with sold := false, controlsMatchingHighwayVehicle := true} ∧
    backupApplies {q with sold := false} ∧
    !backupApplies {deliveryExample false with taxImposedPart2 := true, part2TaxOnlyAircraftJetChapter := true} := by decide +kernel
end TaxLaw.StateProcedureLaw
