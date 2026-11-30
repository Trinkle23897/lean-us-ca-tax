import TaxLaw.LocalRetailCoverage
namespace TaxLaw.RetailTransactionsLawCases
open Lean

inductive Task where
  | platformBuyer (facts : RetailTransactionsLaw.Checkout)
  | truckExcise (facts : RetailTransactionsLaw.TruckInvoice)
  | passengerCar (facts : RetailTransactionsLaw.PassengerInvoice)
  | textRetailTransactions (facts : RetailTransactionsLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | platformBuyer (r : RetailTransactionsLaw.CheckoutResult)
  | truckExcise (r : RetailTransactionsLaw.TruckTaxes)
  | passengerCar (r : Nat × California.Sales.Receipt)
  | textRetailTransactions (r : RetailTransactionsLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .platformBuyer q => toJson q
    | .truckExcise q => toJson q
    | .passengerCar q => toJson q
    | .textRetailTransactions q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .platformBuyer x => return .platformBuyer (← RetailTransactionsLaw.checkout x)
  | .truckExcise x => return .truckExcise (← RetailTransactionsLaw.truckInvoice x)
  | .passengerCar x => return .passengerCar (← RetailTransactionsLaw.passengerTax x)
  | .textRetailTransactions x => return .textRetailTransactions (RetailTransactionsLaw.consequence x)
end TaxLaw.RetailTransactionsLawCases
