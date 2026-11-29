import TaxLaw.ReturnOfTheCompany
namespace TaxLaw.CarryLawCases
open Lean

inductive Task where
  | wageCarry (facts : CarryLaw.StocksAndNOL)
  | businessShares (facts : CarryLaw.OperatingShares)
  | firmCarry (facts : CarryLaw.CorporationBooks)
  | textCarry (facts : CarryLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | wageCarry (r : CarryLaw.StockBooks)
  | businessShares (r : CarryLaw.ShareResult)
  | firmCarry (r : CarryLaw.BothLosses)
  | textCarry (r : CarryLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .wageCarry q => toJson q
    | .businessShares q => toJson q
    | .firmCarry q => toJson q
    | .textCarry q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .wageCarry x => return .wageCarry (← CarryLaw.stocksAndLoss x)
  | .businessShares x => return .businessShares (← CarryLaw.activeLoss x)
  | .firmCarry x => return .firmCarry (← CarryLaw.firmUsingBoth x)
  | .textCarry x => return .textCarry (CarryLaw.consequence x)
end TaxLaw.CarryLawCases
