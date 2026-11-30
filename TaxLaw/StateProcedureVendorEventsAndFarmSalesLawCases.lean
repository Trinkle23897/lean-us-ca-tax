import TaxLaw.StateProcedureVendorEventsAndFarmSalesExamples
namespace TaxLaw.StateProcedureVendorEventsAndFarmSalesLawCases
open Lean

inductive Task where
  | textStateProcedureVendorEventsAndFarmSales (facts : StateProcedureVendorEventsAndFarmSalesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureVendorEventsAndFarmSales (r : StateProcedureVendorEventsAndFarmSalesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureVendorEventsAndFarmSales q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureVendorEventsAndFarmSales x => return .textStateProcedureVendorEventsAndFarmSales (StateProcedureVendorEventsAndFarmSalesLaw.consequence x)
end TaxLaw.StateProcedureVendorEventsAndFarmSalesLawCases
