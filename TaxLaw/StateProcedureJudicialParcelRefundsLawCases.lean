import TaxLaw.StateProcedureJudicialParcelRefundsExamples
namespace TaxLaw.StateProcedureJudicialParcelRefundsLawCases
open Lean

inductive Task where
  | textStateProcedureJudicialParcelRefunds (facts : StateProcedureJudicialParcelRefundsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureJudicialParcelRefunds (r : StateProcedureJudicialParcelRefundsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureJudicialParcelRefunds q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureJudicialParcelRefunds x => return .textStateProcedureJudicialParcelRefunds (StateProcedureJudicialParcelRefundsLaw.consequence x)
end TaxLaw.StateProcedureJudicialParcelRefundsLawCases
