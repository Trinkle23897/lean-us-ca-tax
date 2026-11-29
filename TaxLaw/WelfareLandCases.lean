import TaxLaw.CommittedHousing
namespace TaxLaw.WelfareLandCases
open Lean

inductive Task where
  | lowIncomeUse (facts : WelfareLand.Building)
  | partialUse (facts : WelfareLand.MixedUse)
  | ownerLimit (facts : WelfareLand.PrivateRental)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | lowIncomeUse (r : WelfareLand.Shares)
  | partialUse (r : WelfareLand.Estimate)
  | ownerLimit (r : WelfareLand.PrivateGrant)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .lowIncomeUse q => toJson q
    | .partialUse q => toJson q
    | .ownerLimit q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .lowIncomeUse x => return .lowIncomeUse (← WelfareLand.increase x)
  | .partialUse x => return .partialUse (← WelfareLand.assess x)
  | .ownerLimit x => return .ownerLimit (← WelfareLand.cleared x)
end TaxLaw.WelfareLandCases
