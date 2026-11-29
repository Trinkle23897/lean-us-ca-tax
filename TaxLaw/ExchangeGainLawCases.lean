import TaxLaw.WhereGainsCount
namespace TaxLaw.ExchangeGainLawCases
open Lean

inductive Task where
  | landAfter (facts : ExchangeGainLaw.Follow)
  | ownerEsop (facts : ExchangeGainLaw.OwnerSale)
  | textExchangeGain (facts : ExchangeGainLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | landAfter (r : ExchangeGainLaw.Outcome)
  | ownerEsop (r : ExchangeGainLaw.StockTransfer)
  | textExchangeGain (r : ExchangeGainLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .landAfter q => toJson q
    | .ownerEsop q => toJson q
    | .textExchangeGain q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .landAfter x => return .landAfter (← ExchangeGainLaw.laterSale x)
  | .ownerEsop x => return .ownerEsop (← ExchangeGainLaw.toCooperative x)
  | .textExchangeGain x => return .textExchangeGain (ExchangeGainLaw.consequence x)
end TaxLaw.ExchangeGainLawCases
