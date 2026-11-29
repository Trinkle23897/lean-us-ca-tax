import TaxLaw.MinimumIndex
namespace TaxLaw.PriceIndexCases
open Lean

inductive Task where
  | indexedAmounts (facts : PriceIndex.IndexInput)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | indexedAmounts (r : PriceIndex.Limits)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .indexedAmounts q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .indexedAmounts x => return .indexedAmounts (← PriceIndex.limits x)
end TaxLaw.PriceIndexCases
