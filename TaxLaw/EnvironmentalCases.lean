import TaxLaw.LaterOperators
namespace TaxLaw.EnvironmentalCases
open Lean

inductive Task where
  | annualHazards (facts : Environmental.Waste)
  | caPortCall (facts : Environmental.PortCall)
  | futureOperator (facts : Environmental.Operator)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | annualHazards (r : Environmental.Fees)
  | caPortCall (r : Environmental.PortDues)
  | futureOperator (r : Environmental.Annual)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .annualHazards q => toJson q
    | .caPortCall q => toJson q
    | .futureOperator q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .annualHazards x => return .annualHazards (← Environmental.compute x)
  | .caPortCall x => return .caPortCall (← Environmental.visit x)
  | .futureOperator x => return .futureOperator (← Environmental.operator x)
end TaxLaw.EnvironmentalCases
