import TaxLaw.HealthFundShares
namespace TaxLaw.StampedCases
open Lean

inductive Task where
  | calTobRelief (facts : Stamped.Transaction)
  | stampLine (facts : Stamped.StampLine)
  | ctReturned (facts : Stamped.Claim)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | calTobRelief (r : Stamped.Effects)
  | stampLine (r : Stamped.CreditTerms)
  | ctReturned (r : Stamped.Allowance)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .calTobRelief q => toJson q
    | .stampLine q => toJson q
    | .ctReturned q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .calTobRelief x => return .calTobRelief (← Stamped.taxes x)
  | .stampLine x => return .stampLine (← Stamped.terms x)
  | .ctReturned x => return .ctReturned (Stamped.divided x)
end TaxLaw.StampedCases
