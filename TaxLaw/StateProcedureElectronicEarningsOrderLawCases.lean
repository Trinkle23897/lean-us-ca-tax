import TaxLaw.StateProcedureElectronicEarningsOrderExamples
namespace TaxLaw.StateProcedureElectronicEarningsOrderLawCases
open Lean

inductive Task where
  | textStateProcedureElectronicEarningsOrder (facts : StateProcedureElectronicEarningsOrderLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureElectronicEarningsOrder (r : StateProcedureElectronicEarningsOrderLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureElectronicEarningsOrder q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureElectronicEarningsOrder x => return .textStateProcedureElectronicEarningsOrder (StateProcedureElectronicEarningsOrderLaw.consequence x)
end TaxLaw.StateProcedureElectronicEarningsOrderLawCases
