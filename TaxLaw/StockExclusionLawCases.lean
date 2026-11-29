import TaxLaw.EquityUnderTwoSystems
namespace TaxLaw.StockExclusionLawCases
open Lean

inductive Task where
  | portfolioShares (facts : StockExclusionLaw.Portfolio)
  | secondRound (facts : StockExclusionLaw.Reinvest)
  | apiService (facts : StockExclusionLaw.Fees)
  | textStockExclusion (facts : StockExclusionLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | portfolioShares (r : StockExclusionLaw.SaleReturn)
  | secondRound (r : StockExclusionLaw.Rolled)
  | apiService (r : StockExclusionLaw.Shifted)
  | textStockExclusion (r : StockExclusionLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .portfolioShares q => toJson q
    | .secondRound q => toJson q
    | .apiService q => toJson q
    | .textStockExclusion q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .portfolioShares x => return .portfolioShares (← StockExclusionLaw.sold x)
  | .secondRound x => return .secondRound (← StockExclusionLaw.reinvest x)
  | .apiService x => return .apiService (← StockExclusionLaw.compensation x)
  | .textStockExclusion x => return .textStockExclusion (StockExclusionLaw.consequence x)
end TaxLaw.StockExclusionLawCases
