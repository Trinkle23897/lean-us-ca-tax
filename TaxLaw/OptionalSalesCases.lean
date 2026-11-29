import TaxLaw.SaltScope
namespace TaxLaw.OptionalSalesCases
open Lean

inductive Task where
  | stateWorksheet (facts : OptionalSales.Request)
  | salesDeduction (facts : OptionalSales.Joint)
  | salesBasis (facts : OptionalSales.ProjectCost)
  | carAndIncome (facts : OptionalSales.Connected)
  | saltBegins (facts : OptionalSales.Limits)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | stateWorksheet (r : OptionalSales.Sheet)
  | salesDeduction (r : OptionalSales.Return)
  | salesBasis (r : OptionalSales.Basis)
  | carAndIncome (r : OptionalSales.Account)
  | saltBegins (r : OptionalSales.Parameter)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .stateWorksheet q => toJson q
    | .salesDeduction q => toJson q
    | .salesBasis q => toJson q
    | .carAndIncome q => toJson q
    | .saltBegins q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .stateWorksheet x => return .stateWorksheet (← OptionalSales.worksheet x)
  | .salesDeduction x => return .salesDeduction (← OptionalSales.joint x)
  | .salesBasis x => return .salesBasis (← OptionalSales.project x)
  | .carAndIncome x => return .carAndIncome (← OptionalSales.connect x)
  | .saltBegins x => return .saltBegins (← OptionalSales.parameters x)
end TaxLaw.OptionalSalesCases
