import TaxLaw.CarriersAndPortFuel
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FleetAndOutboundSalesQuestion where
  | ca6366 (facts : SaleExemptionsLaw.CarrierTransaction)
  | ca6366x1 (facts : SaleExemptionsLaw.CarrierTransaction)
  | ca6368 (facts : MarineTransaction)
  | ca6368x1 (facts : MarineTransaction)
  | ca6368x2 (facts : CleanVehicleSale)
  | ca6366x2 (facts : GoodsShipment)
  | ca6380 (facts : SpaceUse)
  | ca6381 (facts : SaleExemptionsLaw.PublicSale)
  | ca6388 (facts : (Shops.ExportTruck × Bool))
  | ca6388x5v20234271 (facts : (Shops.ExportTruck × Bool))
  | ca6388x5v20234272 (facts : (Shops.ExportTruck × Bool))
  | ca6396 (facts : GoodsShipment)
  | ca6402 (facts : SaleExemptionsLaw.Transfer)
  | ca6411 (facts : SaleExemptionsLaw.Transfer)
  deriving Repr, ToJson, FromJson

def fleetAndOutboundSalesPlan : FleetAndOutboundSalesQuestion → Plan RegionalEffect
  | .ca6366 x => aircraftRows "6366" x
  | .ca6366x1 x => aircraftRows "6366.1" x
  | .ca6368 x => marineTransactionRows "6368" x
  | .ca6368x1 x => marineTransactionRows "6368.1" x
  | .ca6368x2 x => cleanVehicleRows "6368.2" x
  | .ca6366x2 x => exportRouteRows "6366.2" x
  | .ca6380 x => spaceSaleRows "6380" x
  | .ca6381 x => publicBuyerRows "6381" x
  | .ca6388 x => exportVehicleRows "6388" .plant x
  | .ca6388x5v20234271 x => exportVehicleRows "CA:6388.5@RTC6388.5.20234271" .interimDealer x
  | .ca6388x5v20234272 x => exportVehicleRows "CA:6388.5@RTC6388.5.20234272" .successorDealer x
  | .ca6396 x => exportRouteRows "6396" x
  | .ca6402 x => interstatePartRows "6402" x
  | .ca6411 x => interstatePartRows "6411" x

abbrev fleetAndOutboundSalesRule := readPlan fleetAndOutboundSalesPlan
theorem fleetAndOutboundSales_cases (key : String) (x : FleetAndOutboundSalesQuestion) (v : Judgments RegionalEffect) :
    resolve (fleetAndOutboundSalesRule key) x = some v ↔ permits (fleetAndOutboundSalesRule key) x v :=
  prescribed_effect _ _ _

inductive AirAndMarineCarrierSalesQuestion where
  | ca6357x5 (facts : SaleExemptionsLaw.AirDelivery)
  | ca6385v20234421 (facts : CarrierSale)
  | ca6385v20234422 (facts : CarrierSale)
  deriving Repr, ToJson, FromJson

def airAndMarineCarrierSalesPlan : AirAndMarineCarrierSalesQuestion → Plan RegionalEffect
  | .ca6357x5 x => internationalFuelRows "6357.5" x
  | .ca6385v20234421 x => carrierPropertyRows "CA:6385@RTC6385.20234421" false x
  | .ca6385v20234422 x => carrierPropertyRows "CA:6385@RTC6385.20234422" true x

abbrev airAndMarineCarrierSalesRule := readPlan airAndMarineCarrierSalesPlan
theorem airAndMarineCarrierSales_cases (key : String) (x : AirAndMarineCarrierSalesQuestion) (v : Judgments RegionalEffect) :
    resolve (airAndMarineCarrierSalesRule key) x = some v ↔ permits (airAndMarineCarrierSalesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
