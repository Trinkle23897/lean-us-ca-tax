import TaxLaw.DistributiveItemsAndClosing

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PartnersInBusinessQuery where
  | code702 (x : FirmItemAccount)
  | code703 (x : FirmItemAccount)
  | code704 (x : CapitalSharing)
  | code705 (x : TaxLaw.FirmPartner.InterestBasis)
  | code706 (x : ChangingPartnership)
  | code707 (x : NonpartnerTransfers)
  | code709 (x : TaxLaw.MembersLaw.InitialCost)
  | code761 (x : VentureAndMember)
  deriving Repr, FromJson, ToJson

def allocatingToPartnersPlan : PartnersInBusinessQuery → Plan Effect
  | .code702 x => ⟨"US:702",memberShares x⟩
  | .code703 x => ⟨"US:703",entityExpenses x⟩
  | .code704 x => ⟨"US:704",contributionSharing x⟩
  | .code705 x => ⟨"US:705",basisUpdates705 x⟩
  | .code706 x => ⟨"US:706",changingShares x⟩
  | .code707 x => ⟨"US:707",businessWithPartner x⟩
  | .code709 x => ⟨"US:709",organizationalItems x⟩
  | .code761 x => ⟨"US:761",ventureDefinitions x⟩

abbrev allocatingToPartnersRule := readPlan allocatingToPartnersPlan
theorem allocatingToPartners_cases (k : String) (q : PartnersInBusinessQuery) (v : Judgments Effect) :
    resolve (allocatingToPartnersRule k) q = some v ↔ permits (allocatingToPartnersRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
