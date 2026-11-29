import TaxLaw.CollectionAlternate
namespace TaxLaw.BillPaymentCases
open Lean

inductive Task where
  | countyMailed (facts : BillPayment.SecuredBill)
  | smallBalance (facts : BillPayment.Difference)
  | repeatedTax (facts : BillPayment.Replicate)
  | taxPartition (facts : BillPayment.Partition)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | countyMailed (r : BillPayment.Penalty)
  | smallBalance (r : BillPayment.Balance)
  | repeatedTax (r : BillPayment.ReturnItem)
  | taxPartition (r : BillPayment.Net)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .countyMailed q => toJson q
    | .smallBalance q => toJson q
    | .repeatedTax q => toJson q
    | .taxPartition q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .countyMailed x => return .countyMailed (← BillPayment.installment x)
  | .smallBalance x => return .smallBalance (BillPayment.amounts x)
  | .repeatedTax x => return .repeatedTax (← BillPayment.replicated x)
  | .taxPartition x => return .taxPartition (← BillPayment.partition x)
end TaxLaw.BillPaymentCases
