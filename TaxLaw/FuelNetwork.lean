import TaxLaw.MarkedFuel
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
inductive Station where
 | refinery | terminal | pipe | vessel | engineTank | rail | other
 deriving DecidableEq
def inSystem : Station → Bool
 | .refinery | .terminal | .pipe | .vessel => true
 | _ => false
def route (start dest : Station) (distinctSites : Bool) :=
 (dest == .terminal && (start == .refinery || start == .vessel || start == .terminal && distinctSites)) ||
 (dest == .vessel && (start == .refinery || start == .terminal))
inductive Importer (α : Type) where
 | noRecord (ownerAtEntry : α)
 | asAgent (importer principal : α)
 | forSelf (importer : α)
def chargeable {α : Type} : Importer α → α
 | .noRecord x | .asAgent _ x | .forSelf x => x
def entered (diesel motorTank aircraftTank operationOnly : Bool) (imported exportReliefSubset : Nat) :=
 if (motorTank || (!diesel && aircraftTank)) && operationOnly then min imported exportReliefSubset
 else imported
theorem tank_relief (diesel air : Bool) (n x : Nat) (h : x ≤ n) :
 entered diesel true air true n x = x := by simp [entered,h]
def conveyance (whereHeld : Station) (buyerForValueTakesTitle buyerTakesPosition : Bool) :=
 if whereHeld == .terminal then buyerTakesPosition else buyerForValueTakesTitle
theorem terminal_title_insufficient (title : Bool) : conveyance .terminal title false = false := by simp [conveyance]
structure Roles where
 enters : Bool
 positionHolder : Bool
 refiner : Bool
 terminalOperator : Bool
 throughputter : Bool
 blender : Bool
def eligibleForSupplyLicense (x : Roles) :=
 x.enters || x.positionHolder || x.refiner || x.terminalOperator || x.throughputter
def supplies (x : Roles) := x.blender || eligibleForSupplyLicense x
theorem blender_included (x : Roles) (h : x.blender) : supplies x := by simp [supplies,h]
def controlsPlace (owns operates controls : Bool) := owns || operates || controls
def shortTitle_7301 : Article "CA:7301" :=
  ⟨CivicProperty.institution "Motor Vehicle Fuel Tax Law"⟩
def shortTitle_60001 : Article "CA:60001" :=
  ⟨CivicProperty.institution "Diesel Fuel Tax Law"⟩
def approved_7305 : Article "CA:7305" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (terminalOrRefinery,licensedSupplierOperator) := q
    terminalOrRefinery && licensedSupplierOperator)⟩
def approved_60005 : Article "CA:60005" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (registeredOperator,terminalMatchingOperator,refineryMatchingRefiner) := q
    registeredOperator && (terminalMatchingOperator || refineryMatchingRefiner))⟩
def bulkMove_7309 : Article "CA:7309" :=
  ⟨onFacts (fun kind : Station => kind == .pipe || kind == .vessel)⟩
def bulkMove_60029 : Article "CA:60029" :=
  ⟨bulkMove_7309.rule⟩
def bulkSystem_7310 : Article "CA:7310" :=
  ⟨onFacts inSystem⟩
def bulkSystem_60030 : Article "CA:60030" :=
  ⟨onFacts inSystem⟩
def enterer_7311 : Article "CA:7311" :=
  ⟨onFacts (chargeable (α := String))⟩
def enterer_60013 : Article "CA:60013" :=
  ⟨enterer_7311.rule⟩
def entryQty_7312 : Article "CA:7312" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (tank,air,ownOperationOnly,imported,taxFreeForExportOrRefundClaimed) := q
    entered false tank air ownOperationOnly imported taxFreeForExportOrRefundClaimed)⟩
def entryQty_60021 : Article "CA:60021" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (tank,air,ownOperationOnly,imported,taxFreeForExportOrRefundClaimed) := q
    entered true tank air ownOperationOnly imported taxFreeForExportOrRefundClaimed)⟩
def tank_7314 : Article "CA:7314" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (onVehicle,suppliesOperation) := q
    onVehicle && suppliesOperation)⟩
def tank_60018 : Article "CA:60018" :=
  ⟨tank_7314.rule⟩
def gallon_7315 : Article "CA:7315" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (correctedInvoice,correctedSettlement,adjusted60F,gallons231CubicInches) := q
    if correctedInvoice && correctedSettlement then adjusted60F else gallons231CubicInches)⟩
def gallon_60025 : Article "CA:60025" :=
  ⟨gallon_7315.rule⟩
def road_7319 : Article "CA:7319" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (publiclyMaintained,openToPublicVehicles) := q
    publiclyMaintained && openToPublicVehicles)⟩
def road_60016 : Article "CA:60016" :=
  ⟨road_7319.rule⟩
def stateBoundary_7321 : Article "CA:7321" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (withinExteriorLimits,_usTerritory) := q
    withinExteriorLimits)⟩
def stateBoundary_60017 : Article "CA:60017" :=
  ⟨stateBoundary_7321.rule⟩
def licensee_7324 : Article "CA:7324" :=
  ⟨onFacts (fun q : Roles × Bool =>
    let (x,supplierLicense) := q
    eligibleForSupplyLicense x && supplierLicense)⟩
def licensee_60015 : Article "CA:60015" :=
  ⟨licensee_7324.rule⟩
def vehicle_7325 : Article "CA:7325" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (selfPropelled,highwayOperationOrSuitability,fixedRailOnly) := q
    selfPropelled && highwayOperationOrSuitability && !fixedRailOnly)⟩
def vehicle_60019 : Article "CA:60019" :=
  ⟨vehicle_7325.rule⟩
def poweredHighway_7327 : Article "CA:7327" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (motorVehicle,correspondingEngine,onHighway) := q
    motorVehicle && correspondingEngine && onHighway)⟩
def poweredHighway_60026 : Article "CA:60026" :=
  ⟨poweredHighway_7327.rule⟩
def poweredTrain_7328 : Article "CA:7328" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (correspondingFuelPowered,ridesRails) := q
    correspondingFuelPowered && ridesRails)⟩
def poweredTrain_60042 : Article "CA:60042" :=
  ⟨poweredTrain_7328.rule⟩
def fuelPerson_7329 : Article "CA:7329" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (naturalOrListedEntity,governmentIncludesUnitedStates,groupActingAsUnit) := q
    naturalOrListedEntity || governmentIncludesUnitedStates || groupActingAsUnit)⟩
def fuelPerson_60008 : Article "CA:60008" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (naturalOrListedEntity,stateOrPoliticalSubdivision,groupActingAsUnit) := q
    naturalOrListedEntity || stateOrPoliticalSubdivision || groupActingAsUnit)⟩
def pipeline_7330 : Article "CA:7330" :=
  ⟨onFacts (fun q : Bool × Station × Station × Bool =>
    let (bulkPipe,start,dest,distinctSites) := q
    bulkPipe && route start dest distinctSites)⟩
def pipeline_60047 : Article "CA:60047" :=
  ⟨pipeline_7330.rule⟩
def operator_7331 : Article "CA:7331" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (owns,operates,controls) := q
    controlsPlace owns operates controls)⟩
def operator_60047_1 : Article "CA:60047.1" :=
  ⟨operator_7331.rule⟩
def operator_7334 : Article "CA:7334" :=
  ⟨operator_7331.rule⟩
def operator_60011 : Article "CA:60011" :=
  ⟨operator_7331.rule⟩
def operator_7340 : Article "CA:7340" :=
  ⟨operator_7331.rule⟩
def operator_60009 : Article "CA:60009" :=
  ⟨operator_7331.rule⟩
def position_7332 : Article "CA:7332" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (recordedInventoryPosition,storageAndTerminalServicesContract,ownsInOwnTerminal) := q
    recordedInventoryPosition || storageAndTerminalServicesContract || ownsInOwnTerminal)⟩
def position_60010 : Article "CA:60010" :=
  ⟨position_7332.rule⟩
def mechanism_7333 : Article "CA:7333" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (refineryOrTerminal,deliversToNonbulk) := q
    refineryOrTerminal && deliversToNonbulk)⟩
def mechanism_60006 : Article "CA:60006" :=
  ⟨mechanism_7333.rule⟩
def refineryClass_7335 : Article "CA:7335" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (producesFromHydrocarbons,mayRemoveByPipeVesselOrRack) := q
    producesFromHydrocarbons && mayRemoveByPipeVesselOrRack)⟩
def refineryClass_60004 : Article "CA:60004" :=
  ⟨refineryClass_7335.rule⟩
def removed_7336 : Article "CA:7336" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (physicalTransfer,useOtherThanProductionMaterial,evaporatedLostDestroyed) := q
    (physicalTransfer || useOtherThanProductionMaterial) && !evaporatedLostDestroyed)⟩
def removed_60007 : Article "CA:60007" :=
  ⟨removed_7336.rule⟩
def saleTest_7337 : Article "CA:7337" :=
  ⟨onFacts (fun q : Station × Bool × Bool =>
    let (site,titleForConsideration,buyerTakesPosition) := q
    conveyance site titleForConsideration buyerTakesPosition)⟩
def saleTest_60048 : Article "CA:60048" :=
  ⟨saleTest_7337.rule⟩
def supplierClass_7338 : Article "CA:7338" :=
  ⟨onFacts supplies⟩
def supplierClass_60033 : Article "CA:60033" :=
  ⟨onFacts supplies⟩
def production_7339_1 : Article "CA:7339.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (makesCorrespondingFuel,refinery) := q
    makesCorrespondingFuel && !refinery)⟩
def production_60003_1 : Article "CA:60003.1" :=
  ⟨production_7339_1.rule⟩
def terminalClass_7339 : Article "CA:7339" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (storesAndDistributesWithBulkSupply,productionAndStorage,mayRemoveAtRack) := q
    (storesAndDistributesWithBulkSupply || productionAndStorage) && mayRemoveAtRack)⟩
def terminalClass_60003 : Article "CA:60003" :=
  ⟨terminalClass_7339.rule⟩
def throughput_7341 : Article "CA:7341" :=
  ⟨onFacts (fun q : Bool × Station × Bool =>
    let (owns,site,position) := q
    position || (owns && inSystem site && site != Station.terminal))⟩
def throughput_60035 : Article "CA:60035" :=
  ⟨throughput_7341.rule⟩
def railOperator_7342 : Article "CA:7342" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (ownsOperatesOrControlsTrain,stateOrFederalRailLicense) := q
    ownsOperatesOrControlsTrain && stateOrFederalRailLicense)⟩
def railOperator_60041 : Article "CA:60041" :=
  ⟨railOperator_7342.rule⟩
def vesselClass_7343 : Article "CA:7343" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (waterborne,transportsCorrespondingFuel) := q
    waterborne && transportsCorrespondingFuel)⟩
def vesselClass_60049 : Article "CA:60049" :=
  ⟨vesselClass_7343.rule⟩
def vesselOperator_7344 : Article "CA:7344" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (operates,controls) := q
    operates || controls)⟩
def vesselOperator_60049_1 : Article "CA:60049.1" :=
  ⟨vesselOperator_7344.rule⟩
def taxPaid_7345 : Article "CA:7345" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (atOrBeforeAcquisitionImposed,gallonsOnEitherBasis) := q
    if atOrBeforeAcquisitionImposed then gallonsOnEitherBasis else 0)⟩
def taxPaid_60048_1 : Article "CA:60048.1" :=
  ⟨taxPaid_7345.rule⟩
end TaxLaw.FuelSale
