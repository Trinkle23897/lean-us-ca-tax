import TaxLaw.BusinessCreditsEmployerFutaExamples
namespace TaxLaw.BusinessCreditsEmployerFutaLawCases
open Lean

inductive Task where
  | textBusinessCreditsEmployerFuta (facts : BusinessCreditsEmployerFutaLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsEmployerFuta (r : BusinessCreditsEmployerFutaLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsEmployerFuta q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsEmployerFuta x => return .textBusinessCreditsEmployerFuta (BusinessCreditsEmployerFutaLaw.consequence x)
end TaxLaw.BusinessCreditsEmployerFutaLawCases
