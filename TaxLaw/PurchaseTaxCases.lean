import TaxLaw.InterstateMerchant
namespace TaxLaw.PurchaseTaxCases
open Lean

inductive Task where
  | useSheet (facts : PurchaseTax.Purchases)
  | remoteOrders (facts : PurchaseTax.Remote)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | useSheet (r : PurchaseTax.Filed)
  | remoteOrders (r : PurchaseTax.Merchant)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .useSheet q => toJson q
    | .remoteOrders q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .useSheet x => return .useSheet (← PurchaseTax.file x)
  | .remoteOrders x => return .remoteOrders (← PurchaseTax.remote x)
end TaxLaw.PurchaseTaxCases
