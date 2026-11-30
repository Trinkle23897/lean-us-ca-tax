import TaxLaw.BusinessCreditsRetailTaxComplianceExamples
namespace TaxLaw.BusinessCreditsRetailTaxComplianceLawCases
open Lean

inductive Task where
  | textBusinessCreditsRetailTaxCompliance (facts : BusinessCreditsRetailTaxComplianceLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsRetailTaxCompliance (r : BusinessCreditsRetailTaxComplianceLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsRetailTaxCompliance q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsRetailTaxCompliance x => return .textBusinessCreditsRetailTaxCompliance (BusinessCreditsRetailTaxComplianceLaw.consequence x)
end TaxLaw.BusinessCreditsRetailTaxComplianceLawCases
