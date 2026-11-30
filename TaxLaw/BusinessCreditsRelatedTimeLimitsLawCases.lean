import TaxLaw.BusinessCreditsRelatedTimeLimitsExamples
namespace TaxLaw.BusinessCreditsRelatedTimeLimitsLawCases
open Lean

inductive Task where
  | textBusinessCreditsRelatedTimeLimits (facts : BusinessCreditsRelatedTimeLimitsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsRelatedTimeLimits (r : BusinessCreditsRelatedTimeLimitsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsRelatedTimeLimits q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsRelatedTimeLimits x => return .textBusinessCreditsRelatedTimeLimits (BusinessCreditsRelatedTimeLimitsLaw.consequence x)
end TaxLaw.BusinessCreditsRelatedTimeLimitsLawCases
