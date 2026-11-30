import TaxLaw.StateProcedureDelinquentParcelBiddingExamples
namespace TaxLaw.StateProcedureDelinquentParcelBiddingLawCases
open Lean

inductive Task where
  | textStateProcedureDelinquentParcelBidding (facts : StateProcedureDelinquentParcelBiddingLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textStateProcedureDelinquentParcelBidding (r : StateProcedureDelinquentParcelBiddingLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textStateProcedureDelinquentParcelBidding q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textStateProcedureDelinquentParcelBidding x => return .textStateProcedureDelinquentParcelBidding (StateProcedureDelinquentParcelBiddingLaw.consequence x)
end TaxLaw.StateProcedureDelinquentParcelBiddingLawCases
