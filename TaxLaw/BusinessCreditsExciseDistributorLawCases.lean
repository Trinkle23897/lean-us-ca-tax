import TaxLaw.BusinessCreditsExciseDistributorExamples
namespace TaxLaw.BusinessCreditsExciseDistributorLawCases
open Lean

inductive Task where
  | textBusinessCreditsExciseDistributor (facts : BusinessCreditsExciseDistributorLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textBusinessCreditsExciseDistributor (r : BusinessCreditsExciseDistributorLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textBusinessCreditsExciseDistributor q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textBusinessCreditsExciseDistributor x => return .textBusinessCreditsExciseDistributor (BusinessCreditsExciseDistributorLaw.consequence x)
end TaxLaw.BusinessCreditsExciseDistributorLawCases
