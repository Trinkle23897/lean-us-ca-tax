import TaxLaw.FuelRecordInspections
import TaxLaw.FuelReturnBalances
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FuelOperatorReportsQuestion where
  | ca60204 (facts : TransportReport)
  | ca7652x5 (facts : TransportReport)
  | ca60204x5 (facts : TransportReport)
  | ca7652x7 (facts : TransportReport)
  | ca60204x6 (facts : TransportReport)
  | ca7652x8 (facts : TransportReport)
  | ca60107 (facts : TransportReport)
  | ca7403x2 (facts : TransportReport)
  deriving Repr, ToJson, FromJson

def fuelOperatorReportsPlan : FuelOperatorReportsQuestion → Plan Effect
  | .ca60204 x => operatorReportRows "60204" x
  | .ca7652x5 x => operatorReportRows "7652.5" x
  | .ca60204x5 x => operatorReportRows "60204.5" x
  | .ca7652x7 x => operatorReportRows "7652.7" x
  | .ca60204x6 x => operatorReportRows "60204.6" x
  | .ca7652x8 x => operatorReportRows "7652.8" x
  | .ca60107 x => operatorReportRows "60107" x
  | .ca7403x2 x => operatorReportRows "7403.2" x

abbrev fuelOperatorReportsRule := readPlan fuelOperatorReportsPlan
theorem fuelOperatorReports_cases (key : String) (x : FuelOperatorReportsQuestion) (v : Judgments Effect) :
    resolve (fuelOperatorReportsRule key) x = some v ↔ permits (fuelOperatorReportsRule key) x v :=
  prescribed_effect _ _ _

inductive RackFilesQuestion where
  | ca8302 (facts : RemovalFile)
  | ca60605 (facts : RemovalFile)
  deriving Repr, ToJson, FromJson

def rackFilesPlan : RackFilesQuestion → Plan Effect
  | .ca8302 x => removalRows "8302" false x
  | .ca60605 x => removalRows "60605" true x

abbrev rackFilesRule := readPlan rackFilesPlan
theorem rackFiles_cases (key : String) (x : RackFilesQuestion) (v : Judgments Effect) :
    resolve (rackFilesRule key) x = some v ↔ permits (rackFilesRule key) x v :=
  prescribed_effect _ _ _

inductive PublicDieselReturnsQuestion where
  | ca60043 (facts : GovernmentFuel)
  | ca60205x5 (facts : GovernmentFuel)
  deriving Repr, ToJson, FromJson

def publicDieselReturnsPlan : PublicDieselReturnsQuestion → Plan Effect
  | .ca60043 x => governmentFuelRows "60043" x
  | .ca60205x5 x => governmentFuelRows "60205.5" x

abbrev publicDieselReturnsRule := readPlan publicDieselReturnsPlan
theorem publicDieselReturns_cases (key : String) (x : PublicDieselReturnsQuestion) (v : Judgments Effect) :
    resolve (publicDieselReturnsRule key) x = some v ↔ permits (publicDieselReturnsRule key) x v :=
  prescribed_effect _ _ _

inductive DieselVisitsQuestion where
  | ca60603 (facts : DieselInspection)
  deriving Repr, ToJson, FromJson

def dieselVisitsPlan : DieselVisitsQuestion → Plan Effect
  | .ca60603 x => dieselInspectionRows "60603" x

abbrev dieselVisitsRule := readPlan dieselVisitsPlan
theorem dieselVisits_cases (key : String) (x : DieselVisitsQuestion) (v : Judgments Effect) :
    resolve (dieselVisitsRule key) x = some v ↔ permits (dieselVisitsRule key) x v :=
  prescribed_effect _ _ _

inductive BadDieselAccountsQuestion where
  | ca60201x3 (facts : DieselBadDebt)
  deriving Repr, ToJson, FromJson

def badDieselAccountsPlan : BadDieselAccountsQuestion → Plan Effect
  | .ca60201x3 x => supplierDebtRows "60201.3" x

abbrev badDieselAccountsRule := readPlan badDieselAccountsPlan
theorem badDieselAccounts_cases (key : String) (x : BadDieselAccountsQuestion) (v : Judgments Effect) :
    resolve (badDieselAccountsRule key) x = some v ↔ permits (badDieselAccountsRule key) x v :=
  prescribed_effect _ _ _

inductive MotorDebtOrderQuestion where
  | ca7658x5 (facts : Nat × ExciseSecurity.Amounts)
  deriving Repr, ToJson, FromJson

def motorDebtOrderPlan : MotorDebtOrderQuestion → Plan Effect
  | .ca7658x5 x => applyFuelPaymentRows "7658.5" x

abbrev motorDebtOrderRule := readPlan motorDebtOrderPlan
theorem motorDebtOrder_cases (key : String) (x : MotorDebtOrderQuestion) (v : Judgments Effect) :
    resolve (motorDebtOrderRule key) x = some v ↔ permits (motorDebtOrderRule key) x v :=
  prescribed_effect _ _ _

inductive CigaretteCarrierSalesQuestion where
  | ca30181 (facts : TobaccoPayment)
  deriving Repr, ToJson, FromJson

def cigaretteCarrierSalesPlan : CigaretteCarrierSalesQuestion → Plan Effect
  | .ca30181 x => tobaccoPaymentRows "30181" x

abbrev cigaretteCarrierSalesRule := readPlan cigaretteCarrierSalesPlan
theorem cigaretteCarrierSales_cases (key : String) (x : CigaretteCarrierSalesQuestion) (v : Judgments Effect) :
    resolve (cigaretteCarrierSalesRule key) x = some v ↔ permits (cigaretteCarrierSalesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
