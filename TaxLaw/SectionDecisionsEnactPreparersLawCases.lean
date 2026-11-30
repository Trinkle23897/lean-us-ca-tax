import TaxLaw.SectionDecisionsEnactPreparersExamples
namespace TaxLaw.SectionDecisionsEnactPreparersLawCases
open Lean

inductive Task where
  | textSectionDecisionsEnactPreparers (facts : SectionDecisionsEnactPreparersLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSectionDecisionsEnactPreparers (r : SectionDecisionsEnactPreparersLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSectionDecisionsEnactPreparers q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSectionDecisionsEnactPreparers x => return .textSectionDecisionsEnactPreparers (SectionDecisionsEnactPreparersLaw.consequence x)
end TaxLaw.SectionDecisionsEnactPreparersLawCases
