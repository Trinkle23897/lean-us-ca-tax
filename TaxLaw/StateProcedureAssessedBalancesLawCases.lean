import TaxLaw.StateProcedureAssessedBalancesExamples
namespace TaxLaw.StateProcedureAssessedBalancesLawCases
open Lean

inductive Task where
  | textStateProcedureAssessedBalances (facts : StateProcedureAssessedBalancesLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureAssessedBalances (r : StateProcedureAssessedBalancesLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureAssessedBalances q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureAssessedBalances x => return .textStateProcedureAssessedBalances (StateProcedureAssessedBalancesLaw.consequence x)
end TaxLaw.StateProcedureAssessedBalancesLawCases
