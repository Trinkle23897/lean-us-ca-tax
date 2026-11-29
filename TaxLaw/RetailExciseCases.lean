import TaxLaw.FundsFromRetail
namespace TaxLaw.RetailExciseCases
open Lean

inductive Task where
  | calCannabis (facts : RetailExcise.Purchase)
  | calOfficerTax (facts : RetailExcise.Officer)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | calCannabis (r : RetailExcise.Slip)
  | calOfficerTax (r : RetailExcise.Liability)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .calCannabis q => toJson q
    | .calOfficerTax q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .calCannabis x => return .calCannabis (← RetailExcise.compute x)
  | .calOfficerTax x => return .calOfficerTax (← RetailExcise.personal x)
end TaxLaw.RetailExciseCases
