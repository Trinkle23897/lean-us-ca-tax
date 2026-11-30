import TaxLaw.UseFuelReporting
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AlternativeFuelAnnualQuestion where
  | ca8651x7 (facts : FlatFuelElection)
  deriving Repr, ToJson, FromJson

def alternativeFuelAnnualPlan : AlternativeFuelAnnualQuestion → Plan RegionalEffect
  | .ca8651x7 x => flatElectionRows "8651.7" x

abbrev alternativeFuelAnnualRule := readPlan alternativeFuelAnnualPlan
theorem alternativeFuelAnnual_cases (key : String) (x : AlternativeFuelAnnualQuestion) (v : Judgments RegionalEffect) :
    resolve (alternativeFuelAnnualRule key) x = some v ↔ permits (alternativeFuelAnnualRule key) x v :=
  prescribed_effect _ _ _

inductive CoveredUseFuelsQuestion where
  | ca8604 (facts : FuelIdentity)
  | ca8657 (facts : FuelIdentity)
  deriving Repr, ToJson, FromJson

def coveredUseFuelsPlan : CoveredUseFuelsQuestion → Plan RegionalEffect
  | .ca8604 x => identityFuelRows "8604" x
  | .ca8657 x => identityFuelRows "8657" x

abbrev coveredUseFuelsRule := readPlan coveredUseFuelsPlan
theorem coveredUseFuels_cases (key : String) (x : CoveredUseFuelsQuestion) (v : Judgments RegionalEffect) :
    resolve (coveredUseFuelsRule key) x = some v ↔ permits (coveredUseFuelsRule key) x v :=
  prescribed_effect _ _ _

inductive AlternativeRoadsQuestion where
  | ca8605 (facts : RoadwayFacts)
  deriving Repr, ToJson, FromJson

def alternativeRoadsPlan : AlternativeRoadsQuestion → Plan RegionalEffect
  | .ca8605 x => useHighwayRows "8605" x

abbrev alternativeRoadsRule := readPlan alternativeRoadsPlan
theorem alternativeRoads_cases (key : String) (x : AlternativeRoadsQuestion) (v : Judgments RegionalEffect) :
    resolve (alternativeRoadsRule key) x = some v ↔ permits (alternativeRoadsRule key) x v :=
  prescribed_effect _ _ _

inductive FarmConstructionUseQuestion where
  | ca8652 (facts : RoadUseProof)
  deriving Repr, ToJson, FromJson

def farmConstructionUsePlan : FarmConstructionUseQuestion → Plan RegionalEffect
  | .ca8652 x => agriculturalFuelRows "8652" x

abbrev farmConstructionUseRule := readPlan farmConstructionUsePlan
theorem farmConstructionUse_cases (key : String) (x : FarmConstructionUseQuestion) (v : Judgments RegionalEffect) :
    resolve (farmConstructionUseRule key) x = some v ↔ permits (farmConstructionUseRule key) x v :=
  prescribed_effect _ _ _

inductive FederalRoadFuelQuestion where
  | ca8654 (facts : (List ReservationSegment))
  deriving Repr, ToJson, FromJson

def federalRoadFuelPlan : FederalRoadFuelQuestion → Plan FuelEffect
  | .ca8654 x => reservationRows "8654" x

abbrev federalRoadFuelRule := readPlan federalRoadFuelPlan
theorem federalRoadFuel_cases (key : String) (x : FederalRoadFuelQuestion) (v : Judgments FuelEffect) :
    resolve (federalRoadFuelRule key) x = some v ↔ permits (federalRoadFuelRule key) x v :=
  prescribed_effect _ _ _

inductive AircraftJetUsersQuestion where
  | ca7389 (facts : JetOperator)
  deriving Repr, ToJson, FromJson

def aircraftJetUsersPlan : AircraftJetUsersQuestion → Plan FuelEffect
  | .ca7389 x => jetOperatorRows "7389" x

abbrev aircraftJetUsersRule := readPlan aircraftJetUsersPlan
theorem aircraftJetUsers_cases (key : String) (x : AircraftJetUsersQuestion) (v : Judgments FuelEffect) :
    resolve (aircraftJetUsersRule key) x = some v ↔ permits (aircraftJetUsersRule key) x v :=
  prescribed_effect _ _ _

inductive GeneralUseFuelQuestion where
  | ca8651 (facts : RoadFuelAssessment)
  deriving Repr, ToJson, FromJson

def generalUseFuelPlan : GeneralUseFuelQuestion → Plan RegionalEffect
  | .ca8651 x => ordinaryFuelSchedule "8651" x

abbrev generalUseFuelRule := readPlan generalUseFuelPlan
theorem generalUseFuel_cases (key : String) (x : GeneralUseFuelQuestion) (v : Judgments RegionalEffect) :
    resolve (generalUseFuelRule key) x = some v ↔ permits (generalUseFuelRule key) x v :=
  prescribed_effect _ _ _

inductive SpecificUseFuelQuestion where
  | ca8651x4 (facts : RoadFuelAssessment)
  | ca8651x5 (facts : RoadFuelAssessment)
  | ca8651x6 (facts : RoadFuelAssessment)
  | ca8651x8 (facts : RoadFuelAssessment)
  | ca8651x9 (facts : RoadFuelAssessment)
  deriving Repr, ToJson, FromJson

def specificUseFuelPlan : SpecificUseFuelQuestion → Plan RegionalEffect
  | .ca8651x4 x => specialUseSchedule "8651.4" x
  | .ca8651x5 x => specialUseSchedule "8651.5" x
  | .ca8651x6 x => specialUseSchedule "8651.6" x
  | .ca8651x8 x => specialUseSchedule "8651.8" x
  | .ca8651x9 x => specialUseSchedule "8651.9" x

abbrev specificUseFuelRule := readPlan specificUseFuelPlan
theorem specificUseFuel_cases (key : String) (x : SpecificUseFuelQuestion) (v : Judgments RegionalEffect) :
    resolve (specificUseFuelRule key) x = some v ↔ permits (specificUseFuelRule key) x v :=
  prescribed_effect _ _ _

inductive UseFuelQuarterlyQuestion where
  | ca8608 (facts : UserFuelReturn)
  | ca8752 (facts : UserFuelReturn)
  deriving Repr, ToJson, FromJson

def useFuelQuarterlyPlan : UseFuelQuarterlyQuestion → Plan RegionalEffect
  | .ca8608 x => userFuelReports "8608" x
  | .ca8752 x => userFuelReports "8752" x

abbrev useFuelQuarterlyRule := readPlan useFuelQuarterlyPlan
theorem useFuelQuarterly_cases (key : String) (x : UseFuelQuarterlyQuestion) (v : Judgments RegionalEffect) :
    resolve (useFuelQuarterlyRule key) x = some v ↔ permits (useFuelQuarterlyRule key) x v :=
  prescribed_effect _ _ _

inductive VendorUseCollectionsQuestion where
  | ca8610 (facts : FuelCollection)
  | ca8732 (facts : FuelCollection)
  deriving Repr, ToJson, FromJson

def vendorUseCollectionsPlan : VendorUseCollectionsQuestion → Plan RegionalEffect
  | .ca8610 x => useVendorRows "8610" x
  | .ca8732 x => useVendorRows "8732" x

abbrev vendorUseCollectionsRule := readPlan vendorUseCollectionsPlan
theorem vendorUseCollections_cases (key : String) (x : VendorUseCollectionsQuestion) (v : Judgments RegionalEffect) :
    resolve (vendorUseCollectionsRule key) x = some v ↔ permits (vendorUseCollectionsRule key) x v :=
  prescribed_effect _ _ _

inductive PublicFuelTransferQuestion where
  | ca8732x1 (facts : PublicFuelAccommodation)
  deriving Repr, ToJson, FromJson

def publicFuelTransferPlan : PublicFuelTransferQuestion → Plan Effect
  | .ca8732x1 x => publicFuelRows "8732.1" x

abbrev publicFuelTransferRule := readPlan publicFuelTransferPlan
theorem publicFuelTransfer_cases (key : String) (x : PublicFuelTransferQuestion) (v : Judgments Effect) :
    resolve (publicFuelTransferRule key) x = some v ↔ permits (publicFuelTransferRule key) x v :=
  prescribed_effect _ _ _

inductive FormerFuelVendorQuestion where
  | ca8716 (facts : UseBusinessTransfer)
  deriving Repr, ToJson, FromJson

def formerFuelVendorPlan : FormerFuelVendorQuestion → Plan Effect
  | .ca8716 x => permitTransferRows "8716" x

abbrev formerFuelVendorRule := readPlan formerFuelVendorPlan
theorem formerFuelVendor_cases (key : String) (x : FormerFuelVendorQuestion) (v : Judgments Effect) :
    resolve (formerFuelVendorRule key) x = some v ↔ permits (formerFuelVendorRule key) x v :=
  prescribed_effect _ _ _

inductive UseRefundFundQuestion where
  | ca9302 (facts : UseFuelFund)
  deriving Repr, ToJson, FromJson

def useRefundFundPlan : UseRefundFundQuestion → Plan Effect
  | .ca9302 x => fuelFundRows "9302" x

abbrev useRefundFundRule := readPlan useRefundFundPlan
theorem useRefundFund_cases (key : String) (x : UseRefundFundQuestion) (v : Judgments Effect) :
    resolve (useRefundFundRule key) x = some v ↔ permits (useRefundFundRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
