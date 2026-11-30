import TaxLaw.DeferredMotorRevenue
import TaxLaw.HistoricVenueApportionment
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StateSalesAccountsQuestion where
  | ca7102 (facts : RetailFundQuarter)
  | ca7102x1 (facts : LostDiesel)
  deriving Repr, ToJson, FromJson

def stateSalesAccountsPlan : StateSalesAccountsQuestion → Plan RegionalEffect
  | .ca7102 x => retailTreasuryRows "7102" x
  | .ca7102x1 x => lostDieselRows "7102.1" x

abbrev stateSalesAccountsRule := readPlan stateSalesAccountsPlan
theorem stateSalesAccounts_cases (key : String) (x : StateSalesAccountsQuestion) (v : Judgments RegionalEffect) :
    resolve (stateSalesAccountsRule key) x = some v ↔ permits (stateSalesAccountsRule key) x v :=
  prescribed_effect _ _ _

inductive HistoricEventSalesQuestion where
  | ca7103 (facts : VenueYear)
  deriving Repr, ToJson, FromJson

def historicEventSalesPlan : HistoricEventSalesQuestion → Plan RegionalEffect
  | .ca7103 x => venueCommissionRows "7103" x

abbrev historicEventSalesRule := readPlan historicEventSalesPlan
theorem historicEventSales_cases (key : String) (x : HistoricEventSalesQuestion) (v : Judgments RegionalEffect) :
    resolve (historicEventSalesRule key) x = some v ↔ permits (historicEventSalesRule key) x v :=
  prescribed_effect _ _ _

inductive MotorReceiptDistributionQuestion where
  | ca7104 (facts : RoadQuarter)
  | ca7104x2 (facts : RoadQuarter)
  | ca7104x3 (facts : BudgetConversion)
  | ca7104x4 (facts : Nat × Nat)
  | ca7105x1 (facts : Nat × Nat)
  | ca7105 (facts : MotorRepayment)
  | ca7106 (facts : MotorRepayment)
  deriving Repr, ToJson, FromJson

def motorReceiptDistributionPlan : MotorReceiptDistributionQuestion → Plan RegionalEffect
  | .ca7104 x => roadFundRows "7104" false x
  | .ca7104x2 x => roadFundRows "7104.2" true x
  | .ca7104x3 x => investmentBudgetRows "7104.3" x
  | .ca7104x4 x => highwaySuccessionRows "7104.4" false x
  | .ca7105x1 x => highwaySuccessionRows "7105.1" true x
  | .ca7105 x => motorRepaymentRows "7105" false x
  | .ca7106 x => motorRepaymentRows "7106" true x

abbrev motorReceiptDistributionRule := readPlan motorReceiptDistributionPlan
theorem motorReceiptDistribution_cases (key : String) (x : MotorReceiptDistributionQuestion) (v : Judgments RegionalEffect) :
    resolve (motorReceiptDistributionRule key) x = some v ↔ permits (motorReceiptDistributionRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
