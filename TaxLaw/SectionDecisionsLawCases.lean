import TaxLaw.SectionDecisionsExamples
namespace TaxLaw.SectionDecisionsLawCases
open Lean

inductive Task where
  | textSectionDecisions (facts : SectionDecisionsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSectionDecisions (r : SectionDecisionsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSectionDecisions q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSectionDecisions x => return .textSectionDecisions (SectionDecisionsLaw.consequence x)
end TaxLaw.SectionDecisionsLawCases
