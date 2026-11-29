import TaxLaw.MobileOffsets
namespace TaxLaw.TelephoneCases
open Lean

inductive Task where
  | phoneLayers (facts : Telephone.Subscription)
  | prepaidLayers (facts : Telephone.Prepaid)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | phoneLayers (r : Telephone.Charges)
  | prepaidLayers (r : Telephone.Ticket)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .phoneLayers q => toJson q
    | .prepaidLayers q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .phoneLayers x => return .phoneLayers (← Telephone.bill x)
  | .prepaidLayers x => return .prepaidLayers (← Telephone.checkout x)
end TaxLaw.TelephoneCases
