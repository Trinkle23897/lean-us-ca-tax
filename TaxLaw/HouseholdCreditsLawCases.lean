import TaxLaw.HouseholdCreditsExamples
namespace TaxLaw.HouseholdCreditsLawCases
open Lean

inductive Task where
  | textHouseholdCredits (facts : HouseholdCreditsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textHouseholdCredits (r : HouseholdCreditsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textHouseholdCredits q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textHouseholdCredits x => return .textHouseholdCredits (HouseholdCreditsLaw.consequence x)
end TaxLaw.HouseholdCreditsLawCases
