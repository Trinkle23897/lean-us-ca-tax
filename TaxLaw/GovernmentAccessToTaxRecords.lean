import TaxLaw.ExciseProtectedRecords
import TaxLaw.LocalRecordsExamination
import TaxLaw.LocalChargeOffset
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FuelAgenciesQuestion where
  | ca50162 (facts : MotorFuelExchange)
  | ca60608 (facts : MotorFuelExchange)
  | ca8255 (facts : MotorFuelExchange)
  | ca9255x1 (facts : MotorFuelExchange)
  deriving Repr, ToJson, FromJson

def fuelAgenciesPlan : FuelAgenciesQuestion → Plan Effect
  | .ca50162 x => fuelInformationRows "50162" x
  | .ca60608 x => fuelInformationRows "60608" x
  | .ca8255 x => fuelInformationRows "8255" x
  | .ca9255x1 x => fuelInformationRows "9255.1" x

abbrev fuelAgenciesRule := readPlan fuelAgenciesPlan
theorem fuelAgencies_cases (key : String) (x : FuelAgenciesQuestion) (v : Judgments Effect) :
    resolve (fuelAgenciesRule key) x = some v ↔ permits (fuelAgenciesRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseConfidentialityQuestion where
  | ca30455 (facts : ExciseFileTransfer)
  | ca43651 (facts : ExciseFileTransfer)
  | ca46751 (facts : ExciseFileTransfer)
  | ca55381 (facts : ExciseFileTransfer)
  | ca9255 (facts : ExciseFileTransfer)
  | ca32455 (facts : ExciseFileTransfer)
  | ca50159 (facts : ExciseFileTransfer)
  deriving Repr, ToJson, FromJson

def exciseConfidentialityPlan : ExciseConfidentialityQuestion → Plan Effect
  | .ca30455 x => exciseSecrecyRows "30455" x
  | .ca43651 x => exciseSecrecyRows "43651" x
  | .ca46751 x => exciseSecrecyRows "46751" x
  | .ca55381 x => exciseSecrecyRows "55381" x
  | .ca9255 x => exciseSecrecyRows "9255" x
  | .ca32455 x => exciseSecrecyRows "32455" x
  | .ca50159 x => exciseSecrecyRows "50159" x

abbrev exciseConfidentialityRule := readPlan exciseConfidentialityPlan
theorem exciseConfidentiality_cases (key : String) (x : ExciseConfidentialityQuestion) (v : Judgments Effect) :
    resolve (exciseConfidentialityRule key) x = some v ↔ permits (exciseConfidentialityRule key) x v :=
  prescribed_effect _ _ _

inductive PublicDebtorListsQuestion where
  | ca19195 (facts : ListedDelinquency)
  | ca7063 (facts : ListedDelinquency)
  deriving Repr, ToJson, FromJson

def publicDebtorListsPlan : PublicDebtorListsQuestion → Plan Effect
  | .ca19195 x => debtorListRows "19195" x
  | .ca7063 x => debtorListRows "7063" x

abbrev publicDebtorListsRule := readPlan publicDebtorListsPlan
theorem publicDebtorLists_cases (key : String) (x : PublicDebtorListsQuestion) (v : Judgments Effect) :
    resolve (publicDebtorListsRule key) x = some v ↔ permits (publicDebtorListsRule key) x v :=
  prescribed_effect _ _ _

inductive ListedDebtorDataQuestion where
  | ca19571 (facts : LicensingRelease)
  | ca19572 (facts : LicensingRelease)
  | ca7057 (facts : LicensingRelease)
  | ca7057x5 (facts : LicensingRelease)
  deriving Repr, ToJson, FromJson

def listedDebtorDataPlan : ListedDebtorDataQuestion → Plan Effect
  | .ca19571 x => licensingReleaseRows "19571" true true x
  | .ca19572 x => licensingReleaseRows "19572" true false x
  | .ca7057 x => licensingReleaseRows "7057" false true x
  | .ca7057x5 x => licensingReleaseRows "7057.5" false false x

abbrev listedDebtorDataRule := readPlan listedDebtorDataPlan
theorem listedDebtorData_cases (key : String) (x : ListedDebtorDataQuestion) (v : Judgments Effect) :
    resolve (listedDebtorDataRule key) x = some v ↔ permits (listedDebtorDataRule key) x v :=
  prescribed_effect _ _ _

inductive RegionalRecordAccessQuestion where
  | ca7056 (facts : RegionalRecordAudit)
  | ca42110 (facts : RegionalRecordAudit)
  deriving Repr, ToJson, FromJson

def regionalRecordAccessPlan : RegionalRecordAccessQuestion → Plan Effect
  | .ca7056 x => localRecordRows "7056" true x
  | .ca42110 x => localRecordRows "42110" false x

abbrev regionalRecordAccessRule := readPlan regionalRecordAccessPlan
theorem regionalRecordAccess_cases (key : String) (x : RegionalRecordAccessQuestion) (v : Judgments Effect) :
    resolve (regionalRecordAccessRule key) x = some v ↔ permits (regionalRecordAccessRule key) x v :=
  prescribed_effect _ _ _

inductive SalesDataIncidentQuestion where
  | ca7056x5 (facts : SalesIncident)
  deriving Repr, ToJson, FromJson

def salesDataIncidentPlan : SalesDataIncidentQuestion → Plan Effect
  | .ca7056x5 x => salesIncidentRows "7056.5" x

abbrev salesDataIncidentRule := readPlan salesDataIncidentPlan
theorem salesDataIncident_cases (key : String) (x : SalesDataIncidentQuestion) (v : Judgments Effect) :
    resolve (salesDataIncidentRule key) x = some v ↔ permits (salesDataIncidentRule key) x v :=
  prescribed_effect _ _ _

inductive ChargeOffsetQuestion where
  | ca42106 (facts : LocalChargeRefund)
  deriving Repr, ToJson, FromJson

def chargeOffsetPlan : ChargeOffsetQuestion → Plan RegionalEffect
  | .ca42106 x => chargeOffsetRows "42106" x

abbrev chargeOffsetRule := readPlan chargeOffsetPlan
theorem chargeOffset_cases (key : String) (x : ChargeOffsetQuestion) (v : Judgments RegionalEffect) :
    resolve (chargeOffsetRule key) x = some v ↔ permits (chargeOffsetRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
