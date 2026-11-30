import TaxLaw.SectionDecisionsEnactHistoricalLeviesExamples
namespace TaxLaw.SectionDecisionsEnactHistoricalLeviesLawCases
open Lean

inductive Task where
  | textSectionDecisionsEnactHistoricalLevies (facts : SectionDecisionsEnactHistoricalLeviesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSectionDecisionsEnactHistoricalLevies (r : SectionDecisionsEnactHistoricalLeviesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSectionDecisionsEnactHistoricalLevies q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSectionDecisionsEnactHistoricalLevies x => return .textSectionDecisionsEnactHistoricalLevies (SectionDecisionsEnactHistoricalLeviesLaw.consequence x)
end TaxLaw.SectionDecisionsEnactHistoricalLeviesLawCases
