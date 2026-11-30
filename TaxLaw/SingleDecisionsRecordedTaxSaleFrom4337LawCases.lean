import TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337Examples
namespace TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337LawCases
open Lean

inductive Task where
  | textSingleDecisionsRecordedTaxSaleFrom4337 (facts : SingleDecisionsRecordedTaxSaleFrom4337Law.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | textSingleDecisionsRecordedTaxSaleFrom4337 (r : SingleDecisionsRecordedTaxSaleFrom4337Law.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .textSingleDecisionsRecordedTaxSaleFrom4337 q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .textSingleDecisionsRecordedTaxSaleFrom4337 x => return .textSingleDecisionsRecordedTaxSaleFrom4337 (SingleDecisionsRecordedTaxSaleFrom4337Law.consequence x)
end TaxLaw.SingleDecisionsRecordedTaxSaleFrom4337LawCases
