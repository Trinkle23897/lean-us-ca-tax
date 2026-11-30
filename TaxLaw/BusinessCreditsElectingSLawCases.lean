import TaxLaw.BusinessCreditsElectingSExamples
namespace TaxLaw.BusinessCreditsElectingSLawCases
open Lean

inductive Task where
  | textBusinessCreditsElectingS (facts : BusinessCreditsElectingSLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsElectingS (r : BusinessCreditsElectingSLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsElectingS q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsElectingS x => return .textBusinessCreditsElectingS (BusinessCreditsElectingSLaw.consequence x)
end TaxLaw.BusinessCreditsElectingSLawCases
