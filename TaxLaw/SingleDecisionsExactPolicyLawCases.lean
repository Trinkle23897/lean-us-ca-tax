import TaxLaw.SingleDecisionsExactPolicyExamples
namespace TaxLaw.SingleDecisionsExactPolicyLawCases
open Lean

inductive Task where
  | textSingleDecisionsExactPolicy (facts : SingleDecisionsExactPolicyLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsExactPolicy (r : SingleDecisionsExactPolicyLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsExactPolicy q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsExactPolicy x => return .textSingleDecisionsExactPolicy (SingleDecisionsExactPolicyLaw.consequence x)
end TaxLaw.SingleDecisionsExactPolicyLawCases
