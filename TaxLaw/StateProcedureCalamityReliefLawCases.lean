import TaxLaw.StateProcedureCalamityReliefExamples
namespace TaxLaw.StateProcedureCalamityReliefLawCases
open Lean

inductive Task where
  | textStateProcedureCalamityRelief (facts : StateProcedureCalamityReliefLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureCalamityRelief (r : StateProcedureCalamityReliefLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureCalamityRelief q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureCalamityRelief x => return .textStateProcedureCalamityRelief (StateProcedureCalamityReliefLaw.consequence x)
end TaxLaw.StateProcedureCalamityReliefLawCases
