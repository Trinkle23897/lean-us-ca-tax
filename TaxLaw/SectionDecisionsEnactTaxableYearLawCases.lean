import TaxLaw.SectionDecisionsEnactTaxableYearExamples
namespace TaxLaw.SectionDecisionsEnactTaxableYearLawCases
open Lean

inductive Task where
  | textSectionDecisionsEnactTaxableYear (facts : SectionDecisionsEnactTaxableYearLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSectionDecisionsEnactTaxableYear (r : SectionDecisionsEnactTaxableYearLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSectionDecisionsEnactTaxableYear q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSectionDecisionsEnactTaxableYear x => return .textSectionDecisionsEnactTaxableYear (SectionDecisionsEnactTaxableYearLaw.consequence x)
end TaxLaw.SectionDecisionsEnactTaxableYearLawCases
