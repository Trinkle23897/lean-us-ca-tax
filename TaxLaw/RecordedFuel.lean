import TaxLaw.SingleRuleBinding
import TaxLaw.ExemptSupply
import TaxLaw.FlightAndStorage
import TaxLaw.FuelClassification
import TaxLaw.FuelNetwork
import TaxLaw.InterstateFuels
import TaxLaw.RackLiability

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedFuelQuestion where
  | productionCA60003_1 («makesCorrespondingFuel» : Bool) («refinery» : Bool)
  | terminalClassCA60003 («storesAndDistributesWithBulkSupply» : Bool) («productionAndStorage» : Bool) («mayRemoveAtRack» : Bool)
  | refineryClassCA60004 («producesFromHydrocarbons» : Bool) («mayRemoveByPipeVesselOrRack» : Bool)
  | approvedCA60005 («registeredOperator» : Bool) («terminalMatchingOperator» : Bool) («refineryMatchingRefiner» : Bool)
  | mechanismCA60006 («refineryOrTerminal» : Bool) («deliversToNonbulk» : Bool)
  | removedCA60007 («physicalTransfer» : Bool) («useOtherThanProductionMaterial» : Bool) («evaporatedLostDestroyed» : Bool)
  | fuelPersonCA60008 («naturalOrListedEntity» : Bool) («stateOrPoliticalSubdivision» : Bool) («groupActingAsUnit» : Bool)
  | operatorCA60009 («owns» : Bool) («operates» : Bool) («controls» : Bool)
  | positionCA60010 («recordedInventoryPosition» : Bool) («storageAndTerminalServicesContract» : Bool) («ownsInOwnTerminal» : Bool)
  | operatorCA60011 («owns» : Bool) («operates» : Bool) («controls» : Bool)
  | blenderCA60012 («makesOrConvertsBlend» : Bool) («outside» : Bool)
  | roadCA60016 («publiclyMaintained» : Bool) («openToPublicVehicles» : Bool)
  | tankCA60018 («onVehicle» : Bool) («suppliesOperation» : Bool)
  | vehicleCA60019 («selfPropelled» : Bool) («highwayOperationOrSuitability» : Bool) («fixedRailOnly» : Bool)
  | entryQtyCA60021 («tank» : Bool) («air» : Bool) («ownOperationOnly» : Bool) («imported» : Nat) («taxFreeForExportOrRefundClaimed» : Nat)
  | gallonCA60025 («correctedInvoice» : Bool) («correctedSettlement» : Bool) («adjusted60F» : Nat) («gallons231CubicInches» : Nat)
  | poweredHighwayCA60026 («motorVehicle» : Bool) («correspondingEngine» : Bool) («onHighway» : Bool)
  | highwayCA60027 («licensed» : Bool) («controlsVehicle» : Bool) («fillsTank» : Bool) («allowedIRS» : Bool)
  | dyedCA60031 («dyedUnderEPAOrIRS» : Bool) («destinedForNontaxableOffHighway» : Bool)
  | undyedCA60032 («epaRequired» : Bool) («irsRequired» : Bool)
  | ultimateSellerCA60036 («sellsUndyedToUser» : Bool) («farmingOnFarm» : Bool) («exemptBusUse» : Bool)
  | ultimateBuyerCA60037 («farmUseForFarming» : Bool) («exemptOperatorInExemptService» : Bool)
  | railOperatorCA60041 («ownsOperatesOrControlsTrain» : Bool) («stateOrFederalRailLicense» : Bool)
  | poweredTrainCA60042 («correspondingFuelPowered» : Bool) («ridesRails» : Bool)
  | retailerCA60044 («soldToOperator» : Bool) («deliveredHereIntoStorageOrHighwayTank» : Bool) («collectsTaxAtSale» : Bool)
  | operatorCA60047_1 («owns» : Bool) («operates» : Bool) («controls» : Bool)
  | taxPaidCA60048_1 («atOrBeforeAcquisitionImposed» : Bool) («gallonsOnEitherBasis» : Nat)
  | vesselOperatorCA60049_1 («operates» : Bool) («controls» : Bool)
  | vesselClassCA60049 («waterborne» : Bool) («transportsCorrespondingFuel» : Bool)
  | atRackCA60051 («n» : Nat) («here» : Bool) («rack» : Bool)
  | permitCA60106_1 («operator» : Bool) («permitInAdvance» : Bool)
  | trainVendorCA60106 («purchaserExecuted» : Bool) («prescribedForm» : Bool) («supplierRetained» : Bool)
  | governmentCA60108 («exemptGallons» : Nat) («day» : Date)
  | contextCA60110 («inChapter» : Bool) («contrary» : Bool)
  | vendorCA60114 («here» : Bool) («qualifiedTankDelivery» : Bool) («collectsAtSale» : Bool) («interstateBuyer» : Bool)
  | priorLicenseCA60120 («qualifiedHereAndAway» : Bool) («interstateUser» : Bool) («exemptPermit» : Bool) («licensed» : Bool)
  deriving Repr, ToJson, FromJson

def recordedFuelPlan : RecordedFuelQuestion → Plan Finding
  | .productionCA60003_1 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.production_60003_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60003.1",[[qualified d (a0) a1 rfl]]⟩
  | .terminalClassCA60003 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.terminalClass_60003.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60003",[[predicate d]]⟩
  | .refineryClassCA60004 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.refineryClass_60004.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60004",[[predicate d]]⟩
  | .approvedCA60005 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.approved_60005.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60005",[[predicate d]]⟩
  | .mechanismCA60006 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.mechanism_60006.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60006",[[predicate d]]⟩
  | .removedCA60007 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.removed_60007.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60007",[[predicate d]]⟩
  | .fuelPersonCA60008 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.fuelPerson_60008.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60008",[[predicate d]]⟩
  | .operatorCA60009 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.operator_60009.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60009",[[predicate d]]⟩
  | .positionCA60010 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.position_60010.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60010",[[predicate d]]⟩
  | .operatorCA60011 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.operator_60011.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60011",[[predicate d]]⟩
  | .blenderCA60012 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.blender_60012.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60012",[[predicate d]]⟩
  | .roadCA60016 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.road_60016.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60016",[[predicate d]]⟩
  | .tankCA60018 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.tank_60018.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60018",[[predicate d]]⟩
  | .vehicleCA60019 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.vehicle_60019.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60019",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .entryQtyCA60021 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Nat := FuelSale.entryQty_60021.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"60021",[[computed d]]⟩
  | .gallonCA60025 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Nat := FuelSale.gallon_60025.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"60025",[alternative d (a0 && a1) (a2) (a3) rfl]⟩
  | .poweredHighwayCA60026 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.poweredHighway_60026.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60026",[[predicate d]]⟩
  | .highwayCA60027 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := FuelSale.highway_60027.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"60027",[[predicate d]]⟩
  | .dyedCA60031 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.dyed_60031.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60031",[[predicate d]]⟩
  | .undyedCA60032 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.undyed_60032.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60032",[[predicate d]]⟩
  | .ultimateSellerCA60036 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.ultimateSeller_60036.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60036",[[predicate d]]⟩
  | .ultimateBuyerCA60037 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.ultimateBuyer_60037.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60037",[[predicate d]]⟩
  | .railOperatorCA60041 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.railOperator_60041.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60041",[[predicate d]]⟩
  | .poweredTrainCA60042 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.poweredTrain_60042.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60042",[[predicate d]]⟩
  | .retailerCA60044 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.retailer_60044.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60044",[[predicate d]]⟩
  | .operatorCA60047_1 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.operator_60047_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60047.1",[[predicate d]]⟩
  | .taxPaidCA60048_1 a0 a1 =>
    let d : SourceReading.Decision Nat := FuelSale.taxPaid_60048_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60048.1",[alternative d (a0) (a1) (0) rfl]⟩
  | .vesselOperatorCA60049_1 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.vesselOperator_60049_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60049.1",[[predicate d]]⟩
  | .vesselClassCA60049 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.vesselClass_60049.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60049",[[predicate d]]⟩
  | .atRackCA60051 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := FuelSale.atRack_60051.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60051",[[computed d]]⟩
  | .permitCA60106_1 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.permit_60106_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60106.1",[[predicate d]]⟩
  | .trainVendorCA60106 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.trainVendor_60106.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"60106",[[predicate d]]⟩
  | .governmentCA60108 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := FuelSale.government_60108.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60108",[[optional d]]⟩
  | .contextCA60110 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.context_60110.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"60110",[[qualified d (a0) a1 rfl]]⟩
  | .vendorCA60114 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := FuelSale.vendor_60114.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"60114",[[predicate d]]⟩
  | .priorLicenseCA60120 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.priorLicense_60120.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"60120",[[computed d]]⟩

def recordedFuelRule := readPlan recordedFuelPlan
theorem recordedFuel_cases (k : String) (x : RecordedFuelQuestion) (v : Judgments Finding) :
    resolve (recordedFuelRule k) x = some v ↔ permits (recordedFuelRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
