import TaxLaw.SectionDecisionsEnactShopsExamples
namespace TaxLaw.SectionDecisionsEnactShopsLawCases
open Lean

inductive Task where
  | textSectionDecisionsEnactShops (facts : SectionDecisionsEnactShopsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSectionDecisionsEnactShops (r : SectionDecisionsEnactShopsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSectionDecisionsEnactShops q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSectionDecisionsEnactShops x => return .textSectionDecisionsEnactShops (SectionDecisionsEnactShopsLaw.consequence x)
end TaxLaw.SectionDecisionsEnactShopsLawCases
