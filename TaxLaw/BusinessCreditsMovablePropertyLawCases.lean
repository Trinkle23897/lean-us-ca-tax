import TaxLaw.BusinessCreditsMovablePropertyExamples
namespace TaxLaw.BusinessCreditsMovablePropertyLawCases
open Lean

inductive Task where
  | textBusinessCreditsMovableProperty (facts : BusinessCreditsMovablePropertyLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsMovableProperty (r : BusinessCreditsMovablePropertyLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsMovableProperty q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsMovableProperty x => return .textBusinessCreditsMovableProperty (BusinessCreditsMovablePropertyLaw.consequence x)
end TaxLaw.BusinessCreditsMovablePropertyLawCases
