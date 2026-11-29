import TaxLaw.AdverseTitle
namespace TaxLaw.DefaultSaleCases
open Lean

inductive Task where
  | sellPower (facts : DefaultSale.Parcel)
  | sellRights (facts : DefaultSale.Auction)
  | sellBid (facts : DefaultSale.Offer)
  | sellUndo (facts : DefaultSale.Rescission)
  | sellByAgreement (facts : DefaultSale.Agreement)
  | sellCloud (facts : DefaultSale.Trial)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | sellPower (r : DefaultSale.Powers)
  | sellRights (r : DefaultSale.Interests)
  | sellBid (r : DefaultSale.SaleFloor)
  | sellUndo (r : DefaultSale.Undo)
  | sellByAgreement (r : DefaultSale.AgreementResult)
  | sellCloud (r : DefaultSale.Remedy)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .sellPower q => toJson q
    | .sellRights q => toJson q
    | .sellBid q => toJson q
    | .sellUndo q => toJson q
    | .sellByAgreement q => toJson q
    | .sellCloud q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .sellPower x => return .sellPower (← DefaultSale.capacity x)
  | .sellRights x => return .sellRights (← DefaultSale.track x)
  | .sellBid x => return .sellBid (← DefaultSale.priceTest x)
  | .sellUndo x => return .sellUndo (← DefaultSale.boardUndo x)
  | .sellByAgreement x => return .sellByAgreement (← DefaultSale.agreement x)
  | .sellCloud x => return .sellCloud (DefaultSale.trial x)
end TaxLaw.DefaultSaleCases
