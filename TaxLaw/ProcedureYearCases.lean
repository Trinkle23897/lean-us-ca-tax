import TaxLaw.BoardPowers
namespace TaxLaw.ProcedureYearCases
open Lean

inductive Task where
  | changeTiming (facts : TaxableYear.Variation)
  | proposedAmounts (facts : TaxableYear.Correction)
  | short540 (facts : TaxableYear.IncomeType)
  | executorPayments (facts : TaxableYear.Fiduciary)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | changeTiming (r : TaxableYear.Applicability)
  | proposedAmounts (r : TaxableYear.Amounts)
  | short540 (r : TaxableYear.TwoTests)
  | executorPayments (r : TaxableYear.Authority)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .changeTiming q => toJson q
    | .proposedAmounts q => toJson q
    | .short540 q => toJson q
    | .executorPayments q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .changeTiming x => return .changeTiming (← TaxableYear.classify x)
  | .proposedAmounts x => return .proposedAmounts (← TaxableYear.exposure x)
  | .short540 x => return .short540 (← TaxableYear.shortReturn x)
  | .executorPayments x => return .executorPayments (← TaxableYear.personalExposure x)
end TaxLaw.ProcedureYearCases
