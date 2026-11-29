import TaxLaw.FeeAccount
namespace TaxLaw.EnforcementFeeCases
open Lean

inductive Task where
  | cost19254 (facts : EnforcementFee.Incidents)
  | protectedISR (facts : EnforcementFee.ISR)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | cost19254 (r : EnforcementFee.Estimate)
  | protectedISR (r : EnforcementFee.Protection)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .cost19254 q => toJson q
    | .protectedISR q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .cost19254 x => return .cost19254 (← EnforcementFee.ask x)
  | .protectedISR x => return .protectedISR (EnforcementFee.process x)
end TaxLaw.EnforcementFeeCases
