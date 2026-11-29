import TaxLaw.ExampleRecords
namespace TaxLaw.GoodsLawCases
open Lean

inductive Task where
  | receiptForGoods (facts : GoodsLaw.Order)
  | shopperReturn (facts : GoodsLaw.Shopper)
  | textGoods (facts : GoodsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | receiptForGoods (r : GoodsLaw.Posting)
  | shopperReturn (r : GoodsLaw.Combined)
  | textGoods (r : GoodsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .receiptForGoods q => toJson q
    | .shopperReturn q => toJson q
    | .textGoods q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .receiptForGoods x => return .receiptForGoods (← GoodsLaw.post x)
  | .shopperReturn x => return .shopperReturn (← GoodsLaw.incomeAndUse x)
  | .textGoods x => return .textGoods (GoodsLaw.consequence x)
end TaxLaw.GoodsLawCases
