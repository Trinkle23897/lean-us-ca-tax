import TaxLaw.CountyLiens
namespace TaxLaw.CountyDeferralCases
open Lean

inductive Task where
  | countyAccount (facts : CountyDeferral.Request)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | countyAccount (r : CountyDeferral.Result)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .countyAccount q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .countyAccount x => return .countyAccount (CountyDeferral.request x)
end TaxLaw.CountyDeferralCases
