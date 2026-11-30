import TaxLaw.SectionDecisionsEnactConformExamples
namespace TaxLaw.SectionDecisionsEnactConformLawCases
open Lean

inductive Task where
  | textSectionDecisionsEnactConform (facts : SectionDecisionsEnactConformLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSectionDecisionsEnactConform (r : SectionDecisionsEnactConformLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSectionDecisionsEnactConform q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSectionDecisionsEnactConform x => return .textSectionDecisionsEnactConform (SectionDecisionsEnactConformLaw.consequence x)
end TaxLaw.SectionDecisionsEnactConformLawCases
