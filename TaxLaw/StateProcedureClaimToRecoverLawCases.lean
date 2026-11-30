import TaxLaw.StateProcedureClaimToRecoverExamples
namespace TaxLaw.StateProcedureClaimToRecoverLawCases
open Lean

inductive Task where
  | textStateProcedureClaimToRecover (facts : StateProcedureClaimToRecoverLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureClaimToRecover (r : StateProcedureClaimToRecoverLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureClaimToRecover q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureClaimToRecover x => return .textStateProcedureClaimToRecover (StateProcedureClaimToRecoverLaw.consequence x)
end TaxLaw.StateProcedureClaimToRecoverLawCases
