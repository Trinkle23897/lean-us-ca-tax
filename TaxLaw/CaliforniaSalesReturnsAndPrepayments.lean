import TaxLaw.DeficiencyPeriodOverrides
import TaxLaw.RedressForFuelPrepayments
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PeriodicRetailFilingQuestion where
  | ca6452 (facts : Merchants.Reporter)
  | ca6452x05 (facts : JetQuarter)
  | ca6453 (facts : (Merchants.ReportOn × Nat))
  | ca6455 (facts : SpecialSalesQuarter)
  | ca6591x3 (facts : Merchants.AircraftReport)
  deriving Repr, ToJson, FromJson

def periodicRetailFilingPlan : PeriodicRetailFilingQuestion → Plan RegionalEffect
  | .ca6452 x => shopReturnRows "6452" x
  | .ca6452x05 x => jetDisclosureRows "6452.05" x
  | .ca6453 x => receiptRows "6453" x
  | .ca6455 x => specialQuarterRows "6455" x
  | .ca6591x3 x => jetAccuracyRows "6591.3" x

abbrev periodicRetailFilingRule := readPlan periodicRetailFilingPlan
theorem periodicRetailFiling_cases (key : String) (x : PeriodicRetailFilingQuestion) (v : Judgments RegionalEffect) :
    resolve (periodicRetailFilingRule key) x = some v ↔ permits (periodicRetailFilingRule key) x v :=
  prescribed_effect _ _ _

inductive AnnualUseAndLimitQuestion where
  | ca6452x1 (facts : UseOnIncome)
  | ca6452x2 (facts : UnelectedUse)
  | ca6487x3 (facts : UseDetermination)
  deriving Repr, ToJson, FromJson

def annualUseAndLimitPlan : AnnualUseAndLimitQuestion → Plan RegionalEffect
  | .ca6452x1 x => annualUseRows "6452.1" x
  | .ca6452x2 x => annualBuyerRows "6452.2" x
  | .ca6487x3 x => electedAssessmentRows "6487.3" x

abbrev annualUseAndLimitRule := readPlan annualUseAndLimitPlan
theorem annualUseAndLimit_cases (key : String) (x : AnnualUseAndLimitQuestion) (v : Judgments RegionalEffect) :
    resolve (annualUseAndLimitRule key) x = some v ↔ permits (annualUseAndLimitRule key) x v :=
  prescribed_effect _ _ _

inductive SpecialSalesNoticeQuestion where
  | ca6487x05 (facts : Merchants.Retail)
  | ca6487x06 (facts : VoluntaryBuyer)
  | ca6487x07 (facts : MarketplaceOutreach)
  | ca6487x2 (facts : DepartingPartner)
  deriving Repr, ToJson, FromJson

def specialSalesNoticePlan : SpecialSalesNoticeQuestion → Plan RegionalEffect
  | .ca6487x05 x => volunteerSellerRows "6487.05" x
  | .ca6487x06 x => volunteerBuyerRows "6487.06" x
  | .ca6487x07 x => marketOutreachRows "6487.07" x
  | .ca6487x2 x => partnerWithdrawalRows "6487.2" x

abbrev specialSalesNoticeRule := readPlan specialSalesNoticePlan
theorem specialSalesNotice_cases (key : String) (x : SpecialSalesNoticeQuestion) (v : Judgments RegionalEffect) :
    resolve (specialSalesNoticeRule key) x = some v ↔ permits (specialSalesNoticeRule key) x v :=
  prescribed_effect _ _ _

inductive MotorRetailAdvancesQuestion where
  | ca6480 (facts : RetailFuelEvent)
  | ca6480x1 (facts : RetailFuelLot)
  | ca6480x2 (facts : FuelRecordDemand)
  | ca6480x4 (facts : UnremittedFuel)
  | ca6480x6 (facts : PrepaymentClaim)
  | ca6480x9 (facts : FarmCertificateUse)
  deriving Repr, ToJson, FromJson

def motorRetailAdvancesPlan : MotorRetailAdvancesQuestion → Plan FuelEffect
  | .ca6480 x => fuelDefinitionRows "6480" x
  | .ca6480x1 x => fuelPrepaymentRows "6480.1" x
  | .ca6480x2 x => prepaymentReportRows "6480.2" x
  | .ca6480x4 x => lateFuelRows "6480.4" x
  | .ca6480x6 x => fuelClaimRows "6480.6" x
  | .ca6480x9 x => farmPrepaymentRows "6480.9" x

abbrev motorRetailAdvancesRule := readPlan motorRetailAdvancesPlan
theorem motorRetailAdvances_cases (key : String) (x : MotorRetailAdvancesQuestion) (v : Judgments FuelEffect) :
    resolve (motorRetailAdvancesRule key) x = some v ↔ permits (motorRetailAdvancesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
