import TaxLaw.HistoricPaid
namespace TaxLaw.RestrictedLandCases
open Lean

inductive Task where
  | discountLand (facts : RestrictedLand.Nonrenewal)
  | marshland (facts : RestrictedLand.Wetland)
  | forestSale (facts : RestrictedLand.Logging)
  | historicPaid (facts : RestrictedLand.HistoricHome)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | discountLand (r : RestrictedLand.Quote)
  | marshland (r : RestrictedLand.WetQuote)
  | forestSale (r : RestrictedLand.LoggingTax)
  | historicPaid (r : Parcel.PaidHome)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .discountLand q => toJson q
    | .marshland q => toJson q
    | .forestSale q => toJson q
    | .historicPaid q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .discountLand x => return .discountLand (← RestrictedLand.appraise x)
  | .marshland x => return .marshland (← RestrictedLand.annualQuote x)
  | .forestSale x => return .forestSale (← RestrictedLand.splitTimber x)
  | .historicPaid x => return .historicPaid (← RestrictedLand.paidHistoric x)
end TaxLaw.RestrictedLandCases
