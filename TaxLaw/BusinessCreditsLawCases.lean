import TaxLaw.BusinessCreditsExamples
namespace TaxLaw.BusinessCreditsLawCases
open Lean

inductive Task where
  | textBusinessCredits (facts : BusinessCreditsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCredits (r : BusinessCreditsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCredits q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCredits x => return .textBusinessCredits (BusinessCreditsLaw.consequence x)
end TaxLaw.BusinessCreditsLawCases
