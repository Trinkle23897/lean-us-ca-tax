import TaxLaw.BusinessCreditsSpecialNoticesExamples
namespace TaxLaw.BusinessCreditsSpecialNoticesLawCases
open Lean

inductive Task where
  | textBusinessCreditsSpecialNotices (facts : BusinessCreditsSpecialNoticesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsSpecialNotices (r : BusinessCreditsSpecialNoticesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsSpecialNotices q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsSpecialNotices x => return .textBusinessCreditsSpecialNotices (BusinessCreditsSpecialNoticesLaw.consequence x)
end TaxLaw.BusinessCreditsSpecialNoticesLawCases
