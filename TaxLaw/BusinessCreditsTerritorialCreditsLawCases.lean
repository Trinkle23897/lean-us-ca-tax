import TaxLaw.BusinessCreditsTerritorialCreditsExamples
namespace TaxLaw.BusinessCreditsTerritorialCreditsLawCases
open Lean

inductive Task where
  | textBusinessCreditsTerritorialCredits (facts : BusinessCreditsTerritorialCreditsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsTerritorialCredits (r : BusinessCreditsTerritorialCreditsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsTerritorialCredits q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsTerritorialCredits x => return .textBusinessCreditsTerritorialCredits (BusinessCreditsTerritorialCreditsLaw.consequence x)
end TaxLaw.BusinessCreditsTerritorialCreditsLawCases
