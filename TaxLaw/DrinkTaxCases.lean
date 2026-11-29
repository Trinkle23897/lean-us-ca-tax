import TaxLaw.BondObligations
namespace TaxLaw.DrinkTaxCases
open Lean

inductive Task where
  | drinkBoth (facts : DrinkTaxes.SalesAccount)
  | exciseFlood (facts : DrinkTaxes.DamageClaim)
  | ttbPeriod (facts : DrinkTaxes.Period)
  | nonbeverage (facts : DrinkTaxes.Drawback)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | drinkBoth (r : DrinkTaxes.DoubleTax)
  | exciseFlood (r : DrinkTaxes.ReliefClaim)
  | ttbPeriod (r : DrinkTaxes.Obligation)
  | nonbeverage (r : DrinkTaxes.TwoClaims)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .drinkBoth q => toJson q
    | .exciseFlood q => toJson q
    | .ttbPeriod q => toJson q
    | .nonbeverage q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .drinkBoth x => return .drinkBoth (← DrinkTaxes.combined x)
  | .exciseFlood x => return .exciseFlood (← DrinkTaxes.lossSupport x)
  | .ttbPeriod x => return .ttbPeriod (← DrinkTaxes.calendar x)
  | .nonbeverage x => return .nonbeverage (← DrinkTaxes.bothClaims x)
end TaxLaw.DrinkTaxCases
