import TaxLaw.UrbanLine
namespace TaxLaw.FuelSaleCases
open Lean

inductive Task where
  | fuelAtPump (facts : FuelSale.Fill)
  | terminalTaxes (facts : FuelSale.Terminal)
  | iftaQuantity (facts : FuelSale.Interstate)
  | dyedLiability (facts : FuelSale.Marked)
  | fuelOption (facts : FuelSale.PowerUse)
  | busLineTax (facts : FuelSale.BusLine)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | fuelAtPump (r : FuelSale.Receipt)
  | terminalTaxes (r : FuelSale.Parties)
  | iftaQuantity (r : FuelSale.Due)
  | dyedLiability (r : FuelSale.ActResult)
  | fuelOption (r : FuelSale.Choice)
  | busLineTax (r : FuelSale.BusBill)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .fuelAtPump q => toJson q
    | .terminalTaxes q => toJson q
    | .iftaQuantity q => toJson q
    | .dyedLiability q => toJson q
    | .fuelOption q => toJson q
    | .busLineTax q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .fuelAtPump x => return .fuelAtPump (← FuelSale.sale x)
  | .terminalTaxes x => return .terminalTaxes (← FuelSale.atTerminal x)
  | .iftaQuantity x => return .iftaQuantity (← FuelSale.truck x)
  | .dyedLiability x => return .dyedLiability (FuelSale.perAct x)
  | .fuelOption x => return .fuelOption (← FuelSale.useCharge x)
  | .busLineTax x => return .busLineTax (← FuelSale.lineCharge x)
end TaxLaw.FuelSaleCases
