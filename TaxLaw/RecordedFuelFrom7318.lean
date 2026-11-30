import TaxLaw.SingleRuleBinding
import TaxLaw.ExemptSupply
import TaxLaw.FlightAndStorage
import TaxLaw.FuelClassification
import TaxLaw.FuelNetwork
import TaxLaw.FuelPermit
import TaxLaw.RackLiability

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedFuelFrom7318Question where
  | alcoholBlendCA7318 («mix» : Bool) («gas» : Nat) («total» : Nat)
  | roadCA7319 («publiclyMaintained» : Bool) («openToPublicVehicles» : Bool)
  | industrialCA7322 («receivesBlendstockByBulk» : Bool) («ownUseMakesOtherThanFinished» : Bool)
  | licensedIndustrialCA7323 («industrial» : Bool) («licensed7460» : Bool)
  | vehicleCA7325 («selfPropelled» : Bool) («highwayOperationOrSuitability» : Bool) («fixedRailOnly» : Bool)
  | coveredCA7326 («gas» : Bool) («aviation» : Bool) («jet» : Bool) («diesel» : Bool) («kerosene» : Bool) («lpg» : Bool) («ng» : Bool) («alcohol» : Bool) («racing» : Bool)
  | poweredHighwayCA7327 («motorVehicle» : Bool) («correspondingEngine» : Bool) («onHighway» : Bool)
  | poweredTrainCA7328 («correspondingFuelPowered» : Bool) («ridesRails» : Bool)
  | fuelPersonCA7329 («naturalOrListedEntity» : Bool) («governmentIncludesUnitedStates» : Bool) («groupActingAsUnit» : Bool)
  | operatorCA7331 («owns» : Bool) («operates» : Bool) («controls» : Bool)
  | positionCA7332 («recordedInventoryPosition» : Bool) («storageAndTerminalServicesContract» : Bool) («ownsInOwnTerminal» : Bool)
  | mechanismCA7333 («refineryOrTerminal» : Bool) («deliversToNonbulk» : Bool)
  | operatorCA7334 («owns» : Bool) («operates» : Bool) («controls» : Bool)
  | refineryClassCA7335 («producesFromHydrocarbons» : Bool) («mayRemoveByPipeVesselOrRack» : Bool)
  | removedCA7336 («physicalTransfer» : Bool) («useOtherThanProductionMaterial» : Bool) («evaporatedLostDestroyed» : Bool)
  | productionCA7339_1 («makesCorrespondingFuel» : Bool) («refinery» : Bool)
  | terminalClassCA7339 («storesAndDistributesWithBulkSupply» : Bool) («productionAndStorage» : Bool) («mayRemoveAtRack» : Bool)
  | operatorCA7340 («owns» : Bool) («operates» : Bool) («controls» : Bool)
  | railOperatorCA7342 («ownsOperatesOrControlsTrain» : Bool) («stateOrFederalRailLicense» : Bool)
  | vesselClassCA7343 («waterborne» : Bool) («transportsCorrespondingFuel» : Bool)
  | vesselOperatorCA7344 («operates» : Bool) («controls» : Bool)
  | taxPaidCA7345 («atOrBeforeAcquisitionImposed» : Bool) («gallonsOnEitherBasis» : Nat)
  | atRackCA7362 («n» : Nat) («here» : Bool) («rack» : Bool)
  | contextCA7385 («inChapter» : Bool) («contrary» : Bool)
  | aircraftCA7386 («poweredDesignedForAir» : Bool) («statutoryExclusion» : Bool)
  | jetFuelCA7387 («inflammableLiquid» : Bool) («jetOrTurbineAircraftPropulsion» : Bool)
  | jetDealerCA7388 («soldToUser» : Bool) («hereToTank» : Bool) («hereToFacilityForWithdrawal» : Bool)
  | jetTankCA7390 («aircraftReceptacle» : Bool) («suppliesPropulsion» : Bool)
  | jetUseCA7391 («here» : Bool) («fueledAircraftTank» : Bool)
  | permitFirstCA7395 («seeksDealerStatus» : Bool)
  | issueCA7396 («application» : Bool) («requiredBondPosted» : Bool)
  | toAeronauticsCA7398 («revenue» : Nat) («lawfulRefunds» : Nat)
  | permitCA7403_1 («operator» : Bool) («permitInAdvance» : Bool)
  | nontransferableCA7453 («securityRequired» : Bool) («deposited» : Bool) («issuedToSamePerson» : Bool) («canceled» : Bool) («revoked» : Bool)
  | industryCA7460 («receivesBulkBlendstock» : Bool) («ownUseNonFinishedProduction» : Bool) («operates» : Bool) («previouslyLicensed» : Bool)
  | carrierCA7470 («pipelineOrVessel» : Bool) («trainTransportsCovered» : Bool) («day» : Date) («licensed» : Bool) («alternativeTrainPermit» : Bool)
  deriving Repr, ToJson, FromJson

def recordedFuelFrom7318Plan : RecordedFuelFrom7318Question → Plan Finding
  | .alcoholBlendCA7318 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.alcoholBlend_7318.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7318",[[predicate d]]⟩
  | .roadCA7319 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.road_7319.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7319",[[predicate d]]⟩
  | .industrialCA7322 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.industrial_7322.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7322",[[predicate d]]⟩
  | .licensedIndustrialCA7323 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.licensedIndustrial_7323.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7323",[[predicate d]]⟩
  | .vehicleCA7325 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.vehicle_7325.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7325",[[qualified d (a0 && a1) a2 rfl]]⟩
  | .coveredCA7326 a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
    let d : SourceReading.Decision Bool := FuelSale.covered_7326.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5,a6,a7,a8))
    ⟨"7326",[[predicate d]]⟩
  | .poweredHighwayCA7327 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.poweredHighway_7327.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7327",[[predicate d]]⟩
  | .poweredTrainCA7328 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.poweredTrain_7328.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7328",[[predicate d]]⟩
  | .fuelPersonCA7329 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.fuelPerson_7329.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7329",[[predicate d]]⟩
  | .operatorCA7331 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.operator_7331.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7331",[[predicate d]]⟩
  | .positionCA7332 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.position_7332.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7332",[[predicate d]]⟩
  | .mechanismCA7333 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.mechanism_7333.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7333",[[predicate d]]⟩
  | .operatorCA7334 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.operator_7334.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7334",[[predicate d]]⟩
  | .refineryClassCA7335 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.refineryClass_7335.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7335",[[predicate d]]⟩
  | .removedCA7336 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.removed_7336.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7336",[[predicate d]]⟩
  | .productionCA7339_1 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.production_7339_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7339.1",[[qualified d (a0) a1 rfl]]⟩
  | .terminalClassCA7339 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.terminalClass_7339.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7339",[[predicate d]]⟩
  | .operatorCA7340 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.operator_7340.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7340",[[predicate d]]⟩
  | .railOperatorCA7342 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.railOperator_7342.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7342",[[predicate d]]⟩
  | .vesselClassCA7343 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.vesselClass_7343.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7343",[[predicate d]]⟩
  | .vesselOperatorCA7344 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.vesselOperator_7344.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7344",[[predicate d]]⟩
  | .taxPaidCA7345 a0 a1 =>
    let d : SourceReading.Decision Nat := FuelSale.taxPaid_7345.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7345",[alternative d (a0) (a1) (0) rfl]⟩
  | .atRackCA7362 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := FuelSale.atRack_7362.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7362",[[computed d]]⟩
  | .contextCA7385 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.context_7385.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7385",[[qualified d (a0) a1 rfl]]⟩
  | .aircraftCA7386 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.aircraft_7386.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7386",[[qualified d (a0) a1 rfl]]⟩
  | .jetFuelCA7387 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.jetFuel_7387.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7387",[[predicate d]]⟩
  | .jetDealerCA7388 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := FuelSale.jetDealer_7388.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"7388",[[predicate d]]⟩
  | .jetTankCA7390 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.jetTank_7390.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7390",[[predicate d]]⟩
  | .jetUseCA7391 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.jetUse_7391.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7391",[[predicate d]]⟩
  | .permitFirstCA7395 a0 =>
    let d : SourceReading.Decision (Bool × String) := FuelSale.permitFirst_7395.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"7395",[[computed d]]⟩
  | .issueCA7396 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.issue_7396.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7396",[[predicate d]]⟩
  | .toAeronauticsCA7398 a0 a1 =>
    let d : SourceReading.Decision Nat := FuelSale.toAeronautics_7398.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7398",[[computed d]]⟩
  | .permitCA7403_1 a0 a1 =>
    let d : SourceReading.Decision Bool := FuelSale.permit_7403_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"7403.1",[[predicate d]]⟩
  | .nontransferableCA7453 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.nontransferable_7453.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"7453",[[computed d]]⟩
  | .industryCA7460 a0 a1 a2 a3 =>
    let d : SourceReading.Decision (Bool × Bool) := FuelSale.industry_7460.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"7460",[[computed d]]⟩
  | .carrierCA7470 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := FuelSale.carrier_7470.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"7470",[[predicate d]]⟩

def recordedFuelFrom7318Rule := readPlan recordedFuelFrom7318Plan
theorem recordedFuelFrom7318_cases (k : String) (x : RecordedFuelFrom7318Question) (v : Judgments Finding) :
    resolve (recordedFuelFrom7318Rule k) x = some v ↔ permits (recordedFuelFrom7318Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
