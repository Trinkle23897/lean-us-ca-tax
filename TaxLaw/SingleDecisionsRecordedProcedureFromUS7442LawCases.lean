import TaxLaw.SingleDecisionsRecordedProcedureFromUS7442Examples
namespace TaxLaw.SingleDecisionsRecordedProcedureFromUS7442LawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedProcedureFromUS7442 (facts : SingleDecisionsRecordedProcedureFromUS7442Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedProcedureFromUS7442 (r : SingleDecisionsRecordedProcedureFromUS7442Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedProcedureFromUS7442 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedProcedureFromUS7442 x => return .textSingleDecisionsRecordedProcedureFromUS7442 (SingleDecisionsRecordedProcedureFromUS7442Law.consequence x)
end TaxLaw.SingleDecisionsRecordedProcedureFromUS7442LawCases
