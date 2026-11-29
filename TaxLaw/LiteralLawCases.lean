import TaxLaw.SuitExamples
namespace TaxLaw.LiteralLawCases
open Lean

inductive Task where
  | textLaw (facts : LiteralLaw.Given)
  | salesJustice (facts : LiteralLaw.Challenge)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textLaw (r : LiteralLaw.DispositionOnSection)
  | salesJustice (r : LiteralLaw.JudgmentAccount)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textLaw q => toJson q
    | .salesJustice q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textLaw x => return .textLaw (LiteralLaw.consequence x)
  | .salesJustice x => return .salesJustice (← LiteralLaw.salesJustice x)
end TaxLaw.LiteralLawCases
