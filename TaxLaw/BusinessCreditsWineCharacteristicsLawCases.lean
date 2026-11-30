import TaxLaw.BusinessCreditsWineCharacteristicsExamples
namespace TaxLaw.BusinessCreditsWineCharacteristicsLawCases
open Lean

inductive Task where
  | textBusinessCreditsWineCharacteristics (facts : BusinessCreditsWineCharacteristicsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsWineCharacteristics (r : BusinessCreditsWineCharacteristicsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsWineCharacteristics q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsWineCharacteristics x => return .textBusinessCreditsWineCharacteristics (BusinessCreditsWineCharacteristicsLaw.consequence x)
end TaxLaw.BusinessCreditsWineCharacteristicsLawCases
