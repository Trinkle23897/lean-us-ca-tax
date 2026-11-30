import TaxLaw.SectionDecisionsEnactProceedingsExamples
namespace TaxLaw.SectionDecisionsEnactProceedingsLawCases
open Lean

inductive Task where
  | textSectionDecisionsEnactProceedings (facts : SectionDecisionsEnactProceedingsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSectionDecisionsEnactProceedings (r : SectionDecisionsEnactProceedingsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSectionDecisionsEnactProceedings q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSectionDecisionsEnactProceedings x => return .textSectionDecisionsEnactProceedings (SectionDecisionsEnactProceedingsLaw.consequence x)
end TaxLaw.SectionDecisionsEnactProceedingsLawCases
