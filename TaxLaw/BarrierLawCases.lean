import TaxLaw.TransactionAndVersion
namespace TaxLaw.BarrierLawCases
open Lean

inductive Task where
  | continuingRents (facts : BarrierLaw.Landlords)
  | limitedPay (facts : BarrierLaw.AwayPartner)
  | officeTaxes (facts : BarrierLaw.MixedCompany)
  | textBarrier (facts : BarrierLaw.Given)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | continuingRents (r : BarrierLaw.LandlordYear)
  | limitedPay (r : BarrierLaw.PartnerResult)
  | officeTaxes (r : BarrierLaw.CompanyRentalYear)
  | textBarrier (r : BarrierLaw.Disposition)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .continuingRents q => toJson q
    | .limitedPay q => toJson q
    | .officeTaxes q => toJson q
    | .textBarrier q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .continuingRents x => return .continuingRents (← BarrierLaw.fileRent x)
  | .limitedPay x => return .limitedPay (← BarrierLaw.partnerTax x)
  | .officeTaxes x => return .officeTaxes (← BarrierLaw.bothOffices x)
  | .textBarrier x => return .textBarrier (BarrierLaw.consequence x)
end TaxLaw.BarrierLawCases
