import TaxLaw.LocalAgencyContracts
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LocalAdministrativeRightsQuestion where
  | ca7200 (facts : LocalJurisdiction)
  | ca7201 (facts : LocalJurisdiction)
  | ca7207 (facts : LocalJurisdiction)
  | ca7221 (facts : LocalJurisdiction)
  | ca7222 (facts : LocalJurisdiction)
  | ca7223 (facts : LocalJurisdiction)
  | ca7224 (facts : LocalJurisdiction)
  | ca7225 (facts : LocalJurisdiction)
  | ca7226 (facts : LocalJurisdiction)
  | ca7204 (facts : TransmittalPeriod)
  | ca7209 (facts : TransmittalPeriod)
  | ca7271 (facts : TransmittalPeriod)
  | ca7269 (facts : TransmittalPeriod)
  deriving Repr, ToJson, FromJson

def localAdministrativeRightsPlan : LocalAdministrativeRightsQuestion → Plan RegionalEffect
  | .ca7200 x => localRightsRows "7200" x
  | .ca7201 x => localRightsRows "7201" x
  | .ca7207 x => localRightsRows "7207" x
  | .ca7221 x => localRightsRows "7221" x
  | .ca7222 x => localRightsRows "7222" x
  | .ca7223 x => localRightsRows "7223" x
  | .ca7224 x => localRightsRows "7224" x
  | .ca7225 x => localRightsRows "7225" x
  | .ca7226 x => localRightsRows "7226" x
  | .ca7204 x => periodicTransferRows "7204" x
  | .ca7209 x => redistributionRows "7209" x
  | .ca7271 x => periodicTransferRows "7271" x
  | .ca7269 x => redistributionRows "7269" x

abbrev localAdministrativeRightsRule := readPlan localAdministrativeRightsPlan
theorem localAdministrativeRights_cases (key : String) (x : LocalAdministrativeRightsQuestion) (v : Judgments RegionalEffect) :
    resolve (localAdministrativeRightsRule key) x = some v ↔ permits (localAdministrativeRightsRule key) x v :=
  prescribed_effect _ _ _

inductive LocalServiceCostsQuestion where
  | ca7204x1 (facts : LocalRefundOffset)
  | ca7212 (facts : PreparingCollection)
  | ca7204x3 (facts : CommissionBudget)
  | ca7271x1 (facts : LocalRefundOffset)
  | ca7272 (facts : PreparingCollection)
  | ca7273 (facts : CommissionBudget)
  | ca7204x4 (facts : RegionalServiceReport)
  | ca7273x2 (facts : RegionalServiceReport)
  | ca7274 (facts : RegionalServiceReport)
  deriving Repr, ToJson, FromJson

def localServiceCostsPlan : LocalServiceCostsQuestion → Plan RegionalEffect
  | .ca7204x1 x => ordinaryOffsetRows "7204.1" false x
  | .ca7212 x => preparationRows "7212" x
  | .ca7204x3 x => serviceCostRows "7204.3" false x
  | .ca7271x1 x => ordinaryOffsetRows "7271.1" true x
  | .ca7272 x => preparationRows "7272" x
  | .ca7273 x => serviceCostRows "7273" true x
  | .ca7204x4 x => serviceReportRows "7204.4" x
  | .ca7273x2 x => serviceReportRows "7273.2" x
  | .ca7274 x => serviceReportRows "7274" x

abbrev localServiceCostsRule := readPlan localServiceCostsPlan
theorem localServiceCosts_cases (key : String) (x : LocalServiceCostsQuestion) (v : Judgments RegionalEffect) :
    resolve (localServiceCostsRule key) x = some v ↔ permits (localServiceCostsRule key) x v :=
  prescribed_effect _ _ _

inductive CountyAdministrationTermQuestion where
  | ca7203x5v19819515 (facts : AdministrationTerm)
  | ca7203x5v19969401 (facts : AdministrationTerm)
  | ca7210 (facts : AdministrationTerm)
  | ca7211 (facts : AdministrationTerm)
  | ca7282x3 (facts : AdministrationTerm)
  deriving Repr, ToJson, FromJson

def countyAdministrationTermPlan : CountyAdministrationTermQuestion → Plan RegionalEffect
  | .ca7203x5v19819515 x => localTerminationRows "CA:7203.5@RTC7203.5.19819515" false x
  | .ca7203x5v19969401 x => localTerminationRows "CA:7203.5@RTC7203.5.19969401" true x
  | .ca7210 x => localPreservationRows "7210" x
  | .ca7211 x => localPreservationRows "7211" x
  | .ca7282x3 x => localPreservationRows "7282.3" x

abbrev countyAdministrationTermRule := readPlan countyAdministrationTermPlan
theorem countyAdministrationTerm_cases (key : String) (x : CountyAdministrationTermQuestion) (v : Judgments RegionalEffect) :
    resolve (countyAdministrationTermRule key) x = some v ↔ permits (countyAdministrationTermRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
