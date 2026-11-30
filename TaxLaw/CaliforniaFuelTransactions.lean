import TaxLaw.FuelSupplierLicensing
import TaxLaw.HistoricalFuelInventory
import TaxLaw.RefineryAndTerminalTaxes
import TaxLaw.HighwayFuelMovements
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SupplierRolesQuestion where
  | ca7338 (facts : FuelEnterprise)
  | ca60033 (facts : FuelEnterprise)
  deriving Repr, ToJson, FromJson

def supplierRolesPlan : SupplierRolesQuestion → Plan Effect
  | .ca7338 x => enterpriseRows "7338" x
  | .ca60033 x => enterpriseRows "60033" x

abbrev supplierRolesRule := readPlan supplierRolesPlan
theorem supplierRoles_cases (key : String) (x : SupplierRolesQuestion) (v : Judgments Effect) :
    resolve (supplierRolesRule key) x = some v ↔ permits (supplierRolesRule key) x v :=
  prescribed_effect _ _ _

inductive FuelRevocationQuestion where
  | ca60181 (facts : FuelEngagement)
  | ca7506 (facts : FuelEngagement)
  deriving Repr, ToJson, FromJson

def fuelRevocationPlan : FuelRevocationQuestion → Plan Effect
  | .ca60181 x => enterpriseRevocations "60181" x
  | .ca7506 x => enterpriseRevocations "7506" x

abbrev fuelRevocationRule := readPlan fuelRevocationPlan
theorem fuelRevocation_cases (key : String) (x : FuelRevocationQuestion) (v : Judgments Effect) :
    resolve (fuelRevocationRule key) x = some v ↔ permits (fuelRevocationRule key) x v :=
  prescribed_effect _ _ _

inductive CombinedFuelPermitsQuestion where
  | ca60151 (facts : FuelEngagement)
  | ca60161 (facts : FuelEngagement)
  deriving Repr, ToJson, FromJson

def combinedFuelPermitsPlan : CombinedFuelPermitsQuestion → Plan Effect
  | .ca60151 x => operatorPermitRows "60151" x
  | .ca60161 x => operatorPermitRows "60161" x

abbrev combinedFuelPermitsRule := readPlan combinedFuelPermitsPlan
theorem combinedFuelPermits_cases (key : String) (x : CombinedFuelPermitsQuestion) (v : Judgments Effect) :
    resolve (combinedFuelPermitsRule key) x = some v ↔ permits (combinedFuelPermitsRule key) x v :=
  prescribed_effect _ _ _

inductive FuelLicenseHearingQuestion where
  | ca60171 (facts : PermitHearing)
  | ca7491 (facts : PermitHearing)
  deriving Repr, ToJson, FromJson

def fuelLicenseHearingPlan : FuelLicenseHearingQuestion → Plan Effect
  | .ca60171 x => refuseFuelLicenseRows "60171" x
  | .ca7491 x => refuseFuelLicenseRows "7491" x

abbrev fuelLicenseHearingRule := readPlan fuelLicenseHearingPlan
theorem fuelLicenseHearing_cases (key : String) (x : FuelLicenseHearingQuestion) (v : Judgments Effect) :
    resolve (fuelLicenseHearingRule key) x = some v ↔ permits (fuelLicenseHearingRule key) x v :=
  prescribed_effect _ _ _

inductive InitialStockTaxQuestion where
  | ca7361 (facts : FuelInventory)
  | ca60050x1 (facts : FuelInventory)
  | ca7653 (facts : FuelInventory)
  | ca60201x1 (facts : FuelInventory)
  deriving Repr, ToJson, FromJson

def initialStockTaxPlan : InitialStockTaxQuestion → Plan FuelEffect
  | .ca7361 x => initialInventoryRows "7361" false false x
  | .ca60050x1 x => initialInventoryRows "60050.1" true false x
  | .ca7653 x => initialInventoryRows "7653" false true x
  | .ca60201x1 x => initialInventoryRows "60201.1" true true x

abbrev initialStockTaxRule := readPlan initialStockTaxPlan
theorem initialStockTax_cases (key : String) (x : InitialStockTaxQuestion) (v : Judgments FuelEffect) :
    resolve (initialStockTaxRule key) x = some v ↔ permits (initialStockTaxRule key) x v :=
  prescribed_effect _ _ _

inductive RaisedStockTaxQuestion where
  | ca7361x1 (facts : FuelInventory)
  | ca7361x2 (facts : FuelInventory)
  | ca60050x2 (facts : FuelInventory)
  deriving Repr, ToJson, FromJson

def raisedStockTaxPlan : RaisedStockTaxQuestion → Plan FuelEffect
  | .ca7361x1 x => storageTaxRows "7361.1" x
  | .ca7361x2 x => storageTaxRows "7361.2" x
  | .ca60050x2 x => storageTaxRows "60050.2" x

abbrev raisedStockTaxRule := readPlan raisedStockTaxPlan
theorem raisedStockTax_cases (key : String) (x : RaisedStockTaxQuestion) (v : Judgments FuelEffect) :
    resolve (raisedStockTaxRule key) x = some v ↔ permits (raisedStockTaxRule key) x v :=
  prescribed_effect _ _ _

inductive FuelRefineryMovementsQuestion where
  | ca60052 (facts : TaxableFuelMove)
  | ca7363 (facts : TaxableFuelMove)
  deriving Repr, ToJson, FromJson

def fuelRefineryMovementsPlan : FuelRefineryMovementsQuestion → Plan FuelEffect
  | .ca60052 x => fuelMovementRows "60052" x
  | .ca7363 x => fuelMovementRows "7363" x

abbrev fuelRefineryMovementsRule := readPlan fuelRefineryMovementsPlan
theorem fuelRefineryMovements_cases (key : String) (x : FuelRefineryMovementsQuestion) (v : Judgments FuelEffect) :
    resolve (fuelRefineryMovementsRule key) x = some v ↔ permits (fuelRefineryMovementsRule key) x v :=
  prescribed_effect _ _ _

inductive RackJointTaxQuestion where
  | ca7370 (facts : TerminalAssessment)
  | ca7371 (facts : TerminalAssessment)
  | ca60059 (facts : TerminalAssessment)
  | ca60060 (facts : TerminalAssessment)
  deriving Repr, ToJson, FromJson

def rackJointTaxPlan : RackJointTaxQuestion → Plan FuelEffect
  | .ca7370 x => atRackRows "7370" false false x
  | .ca7371 x => atRackRows "7371" false true x
  | .ca60059 x => atRackRows "60059" true false x
  | .ca60060 x => atRackRows "60060" true true x

abbrev rackJointTaxRule := readPlan rackJointTaxPlan
theorem rackJointTax_cases (key : String) (x : RackJointTaxQuestion) (v : Judgments FuelEffect) :
    resolve (rackJointTaxRule key) x = some v ↔ permits (rackJointTaxRule key) x v :=
  prescribed_effect _ _ _

inductive TwoPartyFuelRemittanceQuestion where
  | ca7372 (facts : RackPayment)
  | ca60063 (facts : RackPayment)
  deriving Repr, ToJson, FromJson

def twoPartyFuelRemittancePlan : TwoPartyFuelRemittanceQuestion → Plan Effect
  | .ca7372 x => exchangeLiabilityRows "7372" x
  | .ca60063 x => exchangeLiabilityRows "60063" x

abbrev twoPartyFuelRemittanceRule := readPlan twoPartyFuelRemittancePlan
theorem twoPartyFuelRemittance_cases (key : String) (x : TwoPartyFuelRemittanceQuestion) (v : Judgments Effect) :
    resolve (twoPartyFuelRemittanceRule key) x = some v ↔ permits (twoPartyFuelRemittanceRule key) x v :=
  prescribed_effect _ _ _

inductive DivertedSupplierFuelQuestion where
  | ca7373 (facts : LostInventory)
  | ca60064 (facts : LostInventory)
  deriving Repr, ToJson, FromJson

def divertedSupplierFuelPlan : DivertedSupplierFuelQuestion → Plan Effect
  | .ca7373 x => missingStockRows "7373" x
  | .ca60064 x => missingStockRows "60064" x

abbrev divertedSupplierFuelRule := readPlan divertedSupplierFuelPlan
theorem divertedSupplierFuel_cases (key : String) (x : DivertedSupplierFuelQuestion) (v : Judgments Effect) :
    resolve (divertedSupplierFuelRule key) x = some v ↔ permits (divertedSupplierFuelRule key) x v :=
  prescribed_effect _ _ _

inductive DieselCompositionQuestion where
  | ca60022 (facts : DieselDefinition)
  | ca60023 (facts : DieselDefinition)
  deriving Repr, ToJson, FromJson

def dieselCompositionPlan : DieselCompositionQuestion → Plan Effect
  | .ca60022 x => dieselDefinitionRows "60022" x
  | .ca60023 x => dieselDefinitionRows "60023" x

abbrev dieselCompositionRule := readPlan dieselCompositionPlan
theorem dieselComposition_cases (key : String) (x : DieselCompositionQuestion) (v : Judgments Effect) :
    resolve (dieselCompositionRule key) x = some v ↔ permits (dieselCompositionRule key) x v :=
  prescribed_effect _ _ _

inductive FuelConveyanceQuestion where
  | ca7337 (facts : FuelConveyance)
  | ca60048 (facts : FuelConveyance)
  deriving Repr, ToJson, FromJson

def fuelConveyancePlan : FuelConveyanceQuestion → Plan Effect
  | .ca7337 x => conveyanceRows "7337" x
  | .ca60048 x => conveyanceRows "60048" x

abbrev fuelConveyanceRule := readPlan fuelConveyancePlan
theorem fuelConveyance_cases (key : String) (x : FuelConveyanceQuestion) (v : Judgments Effect) :
    resolve (fuelConveyanceRule key) x = some v ↔ permits (fuelConveyanceRule key) x v :=
  prescribed_effect _ _ _

inductive HighwayFuelParticipantsQuestion where
  | ca7320 (facts : FuelDelivery)
  | ca60034 (facts : FuelDelivery)
  deriving Repr, ToJson, FromJson

def highwayFuelParticipantsPlan : HighwayFuelParticipantsQuestion → Plan Effect
  | .ca7320 x => highwayFuelerRows "7320" x
  | .ca60034 x => highwayFuelerRows "60034" x

abbrev highwayFuelParticipantsRule := readPlan highwayFuelParticipantsPlan
theorem highwayFuelParticipants_cases (key : String) (x : HighwayFuelParticipantsQuestion) (v : Judgments Effect) :
    resolve (highwayFuelParticipantsRule key) x = some v ↔ permits (highwayFuelParticipantsRule key) x v :=
  prescribed_effect _ _ _

inductive HighwayBackupTaxQuestion where
  | ca60058 (facts : FuelDelivery)
  | ca7364 (facts : FuelDelivery)
  deriving Repr, ToJson, FromJson

def highwayBackupTaxPlan : HighwayBackupTaxQuestion → Plan FuelEffect
  | .ca60058 x => backupFuelRows "60058" x
  | .ca7364 x => backupFuelRows "7364" x

abbrev highwayBackupTaxRule := readPlan highwayBackupTaxPlan
theorem highwayBackupTax_cases (key : String) (x : HighwayBackupTaxQuestion) (v : Judgments FuelEffect) :
    resolve (highwayBackupTaxRule key) x = some v ↔ permits (highwayBackupTaxRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
