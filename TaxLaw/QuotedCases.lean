import TaxLaw.PrintedQuery
namespace TaxLaw.QuotedCases
open Lean

inductive Task where
  | phrase (facts : Quoted.Query)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | phrase (r : Quoted.Answer)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .phrase q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .phrase x => return .phrase (Quoted.evaluate x)
end TaxLaw.QuotedCases
