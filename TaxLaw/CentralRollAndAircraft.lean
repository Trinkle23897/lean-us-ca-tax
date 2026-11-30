import TaxLaw.PhysicalValueAndPipelines
import TaxLaw.FleetMovements
import TaxLaw.PreallocatedJets
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CentralAssessmentQuestion where
  | ca721x5 (facts : PowerSite)
  | ca722x5 (facts : Nat × California.Date × Bool × Bool × Bool)
  | ca733 (facts : CentralPetition)
  | ca744 (facts : CentralPetition)
  | ca759 (facts : CentralPetition)
  | ca755 (facts : CentralRoll)
  | ca756 (facts : CentralRoll)
  | ca760 (facts : StateSecuredCollection)
  | ca826 (facts : BoardStatement)
  | ca830 (facts : BoardStatement)
  | ca830x1 (facts : BoardStatement)
  | ca833 (facts : BoardRecords)
  | ca863 (facts : EscapedUtility)
  | ca864 (facts : UtilityAudit)
  | ca867 (facts : EscapeCertificate)
  deriving Repr, ToJson, FromJson

def centralAssessmentPlan : CentralAssessmentQuestion → Plan RegionalEffect
  | .ca721x5 x => generatingRows "721.5" x
  | .ca722x5 x => shiftAssessorsRows "722.5" x
  | .ca733 x => centralPetitionRows "733" x
  | .ca744 x => centralPetitionRows "744" x
  | .ca759 x => centralPetitionRows "759" x
  | .ca755 x => centralRollRows "755" x
  | .ca756 x => centralRollRows "756" x
  | .ca760 x => stateEnforcementRows "760" x
  | .ca826 x => stateStatementRows "826" x
  | .ca830 x => stateStatementRows "830" x
  | .ca830x1 x => stateStatementRows "830.1" x
  | .ca833 x => boardRecordRows "833" x
  | .ca863 x => concealedValueRows "863" x
  | .ca864 x => utilityAuditRows "864" x
  | .ca867 x => escapeCertificateRows "867" x

abbrev centralAssessmentRule := readPlan centralAssessmentPlan
theorem centralAssessment_cases (key : String) (x : CentralAssessmentQuestion) (v : Judgments RegionalEffect) :
    resolve (centralAssessmentRule key) x = some v ↔ permits (centralAssessmentRule key) x v :=
  prescribed_effect _ _ _

inductive PhysicalAssetBasisQuestion where
  | ca988 (facts : RecordedProperty)
  | ca995 (facts : RecordedProperty)
  | ca995x2 (facts : RecordedProperty)
  | ca997 (facts : RecordedProperty)
  | ca994 (facts : RollingEquipment)
  | ca996 (facts : Bool × Bool × Bool × Bool × Nat × Nat × Nat)
  | ca998 (facts : Bool × Nat × Int × Option Nat × Bool × Nat)
  | ca1254 (facts : Bool × Bool)
  | ca1365 (facts : Bool × Bool × Bool × Bool × Bool × Bool)
  | ca401x10 (facts : PipelineHistory)
  deriving Repr, ToJson, FromJson

def physicalAssetBasisPlan : PhysicalAssetBasisQuestion → Plan RegionalEffect
  | .ca988 x => recordedRows "988" x
  | .ca995 x => recordedRows "995" x
  | .ca995x2 x => recordedRows "995.2" x
  | .ca997 x => recordedRows "997" x
  | .ca994 x => equipmentRows "994" x
  | .ca996 x => containerRows "996" x
  | .ca998 x => sharedIntervalRows "998" x
  | .ca1254 x => mapDisplayRows "1254" x
  | .ca1365 x => assessorConductRows "1365" x
  | .ca401x10 x => pipelineRows "401.10" x

abbrev physicalAssetBasisRule := readPlan physicalAssetBasisPlan
theorem physicalAssetBasis_cases (key : String) (x : PhysicalAssetBasisQuestion) (v : Judgments RegionalEffect) :
    resolve (physicalAssetBasisRule key) x = some v ↔ permits (physicalAssetBasisRule key) x v :=
  prescribed_effect _ _ _

inductive AllocatedAircraftQuestion where
  | ca1152v20193332 (facts : PreviousFleet)
  | ca1152v20193333 (facts : AirportService)
  | ca1154 (facts : AirportService)
  | ca1155 (facts : AirportService)
  | ca1157 (facts : AirportService)
  | ca1153x5 (facts : AircraftCoordination)
  | ca1160 (facts : FleetManagement)
  | ca1161 (facts : FleetManagement)
  | ca1162 (facts : FleetManagement)
  deriving Repr, ToJson, FromJson

def allocatedAircraftPlan : AllocatedAircraftQuestion → Plan RegionalEffect
  | .ca1152v20193332 x => previousFleetRows "CA:1152@RTC1152.20193332" x
  | .ca1152v20193333 x => airportServiceRows "CA:1152@RTC1152.20193333" x
  | .ca1154 x => airportServiceRows "1154" x
  | .ca1155 x => airportServiceRows "1155" x
  | .ca1157 x => airportServiceRows "1157" x
  | .ca1153x5 x => carrierCoordinationRows "1153.5" x
  | .ca1160 x => fleetMovementRows "1160" x
  | .ca1161 x => fleetMovementRows "1161" x
  | .ca1162 x => fleetMovementRows "1162" x

abbrev allocatedAircraftRule := readPlan allocatedAircraftPlan
theorem allocatedAircraft_cases (key : String) (x : AllocatedAircraftQuestion) (v : Judgments RegionalEffect) :
    resolve (allocatedAircraftRule key) x = some v ↔ permits (allocatedAircraftRule key) x v :=
  prescribed_effect _ _ _

inductive PastAircraftMarketsQuestion where
  | ca401x15 (facts : OlderAircraft)
  | ca401x17 (facts : AirframeSeries)
  deriving Repr, ToJson, FromJson

def pastAircraftMarketsPlan : PastAircraftMarketsQuestion → Plan RegionalEffect
  | .ca401x15 x => oldAircraftRows "401.15" x
  | .ca401x17 x => seriesRows "401.17" x

abbrev pastAircraftMarketsRule := readPlan pastAircraftMarketsPlan
theorem pastAircraftMarkets_cases (key : String) (x : PastAircraftMarketsQuestion) (v : Judgments RegionalEffect) :
    resolve (pastAircraftMarketsRule key) x = some v ↔ permits (pastAircraftMarketsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
