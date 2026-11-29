import TaxLaw.SettlementDiscount
namespace TaxLaw.SpecialTransferCases
open Lean

inductive Task where
  | receivePremium (facts : SpecialTransfers.RepurchaseReturn)
  | factoringSale (facts : SpecialTransfers.Settlement)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | receivePremium (r : SpecialTransfers.PremiumTax)
  | factoringSale (r : SpecialTransfers.Invoice)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .receivePremium q => toJson q
    | .factoringSale q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .receivePremium x => return .receivePremium (← SpecialTransfers.repurchased x)
  | .factoringSale x => return .factoringSale (← SpecialTransfers.assess x)
end TaxLaw.SpecialTransferCases
