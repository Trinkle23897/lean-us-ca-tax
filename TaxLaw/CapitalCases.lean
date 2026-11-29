import TaxLaw.ExcessFund
namespace TaxLaw.CapitalCases
open Lean

inductive Task where
  | investFutures (facts : Markets.TradingYear)
  | deemedSale (facts : Markets.ProtectedLot)
  | timeSale (facts : Markets.Convert)
  | subdivide (facts : Markets.RealEstate)
  | lossStock (facts : Markets.Investor)
  | assetSales (facts : Markets.BusinessSale)
  | bondGains (facts : Markets.DebtSale)
  | taxQEF (facts : Markets.FundInvestor)
  | listFund (facts : Markets.FundTrade)
  | excessFund (facts : Markets.DefaultFund)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | investFutures (r : Markets.Trades)
  | deemedSale (r : Markets.Held)
  | timeSale (r : Markets.ConvertTax)
  | subdivide (r : Markets.LotYear)
  | lossStock (r : Markets.EquityLoss)
  | assetSales (r : Markets.SaleTaxes)
  | bondGains (r : Markets.DebtTaxes)
  | taxQEF (r : Markets.QReport)
  | listFund (r : Markets.TradeTax)
  | excessFund (r : Markets.ChargeReport)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .investFutures q => toJson q
    | .deemedSale q => toJson q
    | .timeSale q => toJson q
    | .subdivide q => toJson q
    | .lossStock q => toJson q
    | .assetSales q => toJson q
    | .bondGains q => toJson q
    | .taxQEF q => toJson q
    | .listFund q => toJson q
    | .excessFund q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .investFutures x => return .investFutures (← Markets.settle x)
  | .deemedSale x => return .deemedSale (← Markets.hedged x)
  | .timeSale x => return .timeSale (← Markets.timeSale x)
  | .subdivide x => return .subdivide (← Markets.subdivide x)
  | .lossStock x => return .lossStock (← Markets.sellOriginal x)
  | .assetSales x => return .assetSales (← Markets.sellBusiness x)
  | .bondGains x => return .bondGains (← Markets.sellDebt x)
  | .taxQEF x => return .taxQEF (← Markets.annualQ x)
  | .listFund x => return .listFund (← Markets.electMark x)
  | .excessFund x => return .excessFund (← Markets.defaultTax x)
end TaxLaw.CapitalCases
