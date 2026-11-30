import TaxLaw.SingleDecisionsExamples
namespace TaxLaw.SingleDecisionsLawCases
open Lean

inductive Task where
  | textSingleDecisions (facts : SingleDecisionsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisions (r : SingleDecisionsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisions q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisions x => return .textSingleDecisions (SingleDecisionsLaw.consequence x)
end TaxLaw.SingleDecisionsLawCases
