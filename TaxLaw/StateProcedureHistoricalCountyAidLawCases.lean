import TaxLaw.StateProcedureHistoricalCountyAidExamples
namespace TaxLaw.StateProcedureHistoricalCountyAidLawCases
open Lean

inductive Task where
  | textStateProcedureHistoricalCountyAid (facts : StateProcedureHistoricalCountyAidLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureHistoricalCountyAid (r : StateProcedureHistoricalCountyAidLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureHistoricalCountyAid q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureHistoricalCountyAid x => return .textStateProcedureHistoricalCountyAid (StateProcedureHistoricalCountyAidLaw.consequence x)
end TaxLaw.StateProcedureHistoricalCountyAidLawCases
