import TaxLaw.TaxCertificates
namespace TaxLaw.SaleProceedsCases
open Lean

inductive Task where
  | surplus (facts : SaleProceeds.Proceeds)
  | claimDay (facts : SaleProceeds.Claim)
  | reserveShift (facts : SaleProceeds.Teeter)
  | certificateSale (facts : SaleProceeds.Certificate)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | surplus (r : SaleProceeds.Allocation)
  | claimDay (r : SaleProceeds.Status)
  | reserveShift (r : SaleProceeds.Reserve)
  | certificateSale (r : SaleProceeds.Placement)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .surplus q => toJson q
    | .claimDay q => toJson q
    | .reserveShift q => toJson q
    | .certificateSale q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .surplus x => return .surplus (← SaleProceeds.proceeds x)
  | .claimDay x => return .claimDay (← SaleProceeds.claimDate x)
  | .reserveShift x => return .reserveShift (← SaleProceeds.reserve x)
  | .certificateSale x => return .certificateSale (← SaleProceeds.place x)
end TaxLaw.SaleProceedsCases
