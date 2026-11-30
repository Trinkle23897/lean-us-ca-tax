import TaxLaw.StateProcedureCriminalCourtRulemakingExamples
namespace TaxLaw.StateProcedureCriminalCourtRulemakingLawCases
open Lean

inductive Task where
  | textStateProcedureCriminalCourtRulemaking (facts : StateProcedureCriminalCourtRulemakingLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureCriminalCourtRulemaking (r : StateProcedureCriminalCourtRulemakingLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureCriminalCourtRulemaking q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureCriminalCourtRulemaking x => return .textStateProcedureCriminalCourtRulemaking (StateProcedureCriminalCourtRulemakingLaw.consequence x)
end TaxLaw.StateProcedureCriminalCourtRulemakingLawCases
