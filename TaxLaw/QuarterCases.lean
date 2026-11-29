import TaxLaw.QuarterReceipts
namespace TaxLaw.QuarterCases
open Lean

inductive Task where
  | quarterAmendment (facts : HistoricalLevies.Assessment)
  | quarterReceipts (facts : HistoricalLevies.Quarter)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | quarterAmendment (r : HistoricalLevies.HistoricalTax)
  | quarterReceipts (r : HistoricalLevies.Taxes)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .quarterAmendment q => toJson q
    | .quarterReceipts q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .quarterAmendment x => return .quarterAmendment (← HistoricalLevies.liability x)
  | .quarterReceipts x => return .quarterReceipts (← HistoricalLevies.tax x)
end TaxLaw.QuarterCases
