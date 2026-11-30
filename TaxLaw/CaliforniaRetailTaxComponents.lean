import TaxLaw.QuarterCentAndDiesel
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RetailRateChangesQuestion where
  | ca6201x7 (facts : (RetailLayerEvent × Bool))
  | ca6051x1 (facts : RetailLayerEvent)
  | ca6051x15 (facts : StateEarmark)
  | ca6051x2 (facts : LocalFundEvent)
  | ca6051x4 (facts : NovemberReserve)
  | ca6051x45 (facts : NovemberReserve)
  | ca6051x5 (facts : RecoveryEvent)
  | ca6201x1 (facts : RetailLayerEvent)
  | ca6201x15 (facts : StateEarmark)
  | ca6201x2 (facts : LocalFundEvent)
  | ca6201x4 (facts : NovemberReserve)
  | ca6201x45 (facts : NovemberReserve)
  | ca6201x5 (facts : RecoveryEvent)
  deriving Repr, ToJson, FromJson

def retailRateChangesPlan : RetailRateChangesQuestion → Plan RegionalEffect
  | .ca6201x7 x => bridgeLayerRows "6201.7" x
  | .ca6051x1 x => temporaryLayerRows "6051.1" true x
  | .ca6051x15 x => stateEarmarkRows "6051.15" x
  | .ca6051x2 x => halfPercentRows "6051.2" true x
  | .ca6051x4 x => quarterReserveRows "6051.4" true false x
  | .ca6051x45 x => quarterReserveRows "6051.45" true true x
  | .ca6051x5 x => recoveryTaxRows "6051.5" true x
  | .ca6201x1 x => temporaryLayerRows "6201.1" false x
  | .ca6201x15 x => stateEarmarkRows "6201.15" x
  | .ca6201x2 x => halfPercentRows "6201.2" false x
  | .ca6201x4 x => quarterReserveRows "6201.4" false false x
  | .ca6201x45 x => quarterReserveRows "6201.45" false true x
  | .ca6201x5 x => recoveryTaxRows "6201.5" false x

abbrev retailRateChangesRule := readPlan retailRateChangesPlan
theorem retailRateChanges_cases (key : String) (x : RetailRateChangesQuestion) (v : Judgments RegionalEffect) :
    resolve (retailRateChangesRule key) x = some v ↔ permits (retailRateChangesRule key) x v :=
  prescribed_effect _ _ _

inductive DieselSalesAndTransitQuestion where
  | ca6051x8 (facts : DieselCharge)
  | ca6201x8 (facts : DieselCharge)
  | ca6357x1 (facts : DieselCharge)
  | ca6357x3 (facts : DieselCharge)
  deriving Repr, ToJson, FromJson

def dieselSalesAndTransitPlan : DieselSalesAndTransitQuestion → Plan RegionalEffect
  | .ca6051x8 x => dieselTaxRows "6051.8" x
  | .ca6201x8 x => dieselTaxRows "6201.8" x
  | .ca6357x1 x => dieselTaxRows "6357.1" x
  | .ca6357x3 x => dieselTaxRows "6357.3" x

abbrev dieselSalesAndTransitRule := readPlan dieselSalesAndTransitPlan
theorem dieselSalesAndTransit_cases (key : String) (x : DieselSalesAndTransitQuestion) (v : Judgments RegionalEffect) :
    resolve (dieselSalesAndTransitRule key) x = some v ↔ permits (dieselSalesAndTransitRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
