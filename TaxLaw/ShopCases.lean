import TaxLaw.DonatedStock
namespace TaxLaw.ShopCases
open Lean

inductive Task where
  | dropRoute (facts : Shops.Order)
  | newDigital (facts : Shops.ProgramOrder)
  | declaredSalesBase (facts : Shops.AccountOrder)
  | factoryTax (facts : Shops.Manufacturing)
  | carryTax (facts : Shops.TwoTrips)
  | dealerExport (facts : Shops.ExportTruck)
  | maritimeFuel (facts : Shops.Cargo)
  | changeConsumer (facts : Shops.Funding)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | dropRoute (r : Shops.Delivered)
  | newDigital (r : Shops.Comparison)
  | declaredSalesBase (r : Shops.CashInvoice)
  | factoryTax (r : Shops.BuildingTax)
  | carryTax (r : Shops.ReturnTravel)
  | dealerExport (r : Shops.ExportFinding)
  | maritimeFuel (r : Shops.CargoBase)
  | changeConsumer (r : Shops.DistinctSales)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .dropRoute q => toJson q
    | .newDigital q => toJson q
    | .declaredSalesBase q => toJson q
    | .factoryTax q => toJson q
    | .carryTax q => toJson q
    | .dealerExport q => toJson q
    | .maritimeFuel q => toJson q
    | .changeConsumer q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .dropRoute x => return .dropRoute (← Shops.saleThrough x)
  | .newDigital x => return .newDigital (← Shops.programExample x)
  | .declaredSalesBase x => return .declaredSalesBase (← Shops.invoice x)
  | .factoryTax x => return .factoryTax (← Shops.buildingTax x)
  | .carryTax x => return .carryTax (← Shops.travelBill x)
  | .dealerExport x => return .dealerExport (← Shops.exportEligibility x)
  | .maritimeFuel x => return .maritimeFuel (← Shops.reportShip x)
  | .changeConsumer x => return .changeConsumer (← Shops.fund x)
end TaxLaw.ShopCases
