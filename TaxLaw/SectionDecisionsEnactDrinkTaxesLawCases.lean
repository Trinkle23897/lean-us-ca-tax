import TaxLaw.SectionDecisionsEnactDrinkTaxesExamples
namespace TaxLaw.SectionDecisionsEnactDrinkTaxesLawCases
open Lean

inductive Task where
  | textSectionDecisionsEnactDrinkTaxes (facts : SectionDecisionsEnactDrinkTaxesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSectionDecisionsEnactDrinkTaxes (r : SectionDecisionsEnactDrinkTaxesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSectionDecisionsEnactDrinkTaxes q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSectionDecisionsEnactDrinkTaxes x => return .textSectionDecisionsEnactDrinkTaxes (SectionDecisionsEnactDrinkTaxesLaw.consequence x)
end TaxLaw.SectionDecisionsEnactDrinkTaxesLawCases
