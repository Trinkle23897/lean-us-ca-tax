import TaxLaw.ProducerLoanRestrictions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Markets (Fraction)
inductive ProductBan where
  | unrestricted | controlledLease | intangible | exportControl | softwood | presidentialShortage
  deriving Repr, ToJson, FromJson, DecidableEq
structure MadeForExport where
  usProductionByNonDISC : Bool
  ordinarySaleLeaseAbroad : Bool
  fairValue : Nat
  appraisedImports : Nat
  restriction : ProductBan
  depletable : Bool
  primaryEnergyOrUranium : Bool
  qualifiedProcessingValue : Nat
  deriving Repr, ToJson, FromJson
def exportDefinition (x : MadeForExport) : Overseas.ExportProperty :=
  ⟨x.usProductionByNonDISC,x.ordinarySaleLeaseAbroad,x.fairValue,x.appraisedImports,
   x.restriction != .unrestricted,x.depletable,x.primaryEnergyOrUranium,x.qualifiedProcessingValue⟩
def discProperty (x : MadeForExport) := Overseas.exported (exportDefinition x)
structure ExportAffiliate where
  directVote : Fraction
  adjustedGroupVote : Fraction
  foreign : Bool
  narrowReceipts : Fraction
  narrowQualifiedAssets : Fraction
  exclusiveRealEstate : Bool
  supportsExportReceipts : Bool
  deriving Repr, ToJson, FromJson
def sufficient95 (x : Fraction) := x.valid && Overseas.passes95 x
def narrowAffiliate (x : ExportAffiliate) :=
  x.foreign && x.directVote.majority && sufficient95 x.narrowReceipts && sufficient95 x.narrowQualifiedAssets
def holdsFacilities (x : ExportAffiliate) := x.foreign && x.directVote.majority && x.exclusiveRealEstate
def smallAffiliate (x : ExportAffiliate) :=
  x.foreign && x.adjustedGroupVote.valid && 10*x.adjustedGroupVote.owned < x.adjustedGroupVote.total &&
    x.supportsExportReceipts
def affiliateStatus (x : ExportAffiliate) :=
  x.directVote.valid && x.adjustedGroupVote.valid &&
    x.directVote.owned*x.adjustedGroupVote.total ≤ x.adjustedGroupVote.owned*x.directVote.total &&
    (narrowAffiliate x || holdsFacilities x || smallAffiliate x)
def exportPropertyRows (x : MadeForExport) (present : Bool) : List Finding :=
  let barred := fun k => amountIf (present && x.restriction == k) 0
  let yes := fun p => instructionIf (present && p)
  [yes (discProperty x) "Export property.",yes x.usProductionByNonDISC "U.S. production by non-DISC.",
   yes x.ordinarySaleLeaseAbroad "Ordinary supply for direct foreign use.",
   ratioIf present x.appraisedImports x.fairValue,amountIf present x.appraisedImports,
   yes (!discProperty x) "Outside export property definition.",
   barred .controlledLease,barred .intangible,yes x.depletable "Apply depletion and processing rules.",
   barred .exportControl,barred .softwood,
   ratioIf (present && x.depletable) x.qualifiedProcessingValue x.fairValue ++
     amountIf (present && x.primaryEnergyOrUranium) 0,barred .presidentialShortage]
def affiliatedExportRows (x : ExportAffiliate) (present : Bool) : List Finding :=
  let ratio := fun (p : Fraction) => ratioIf present p.owned p.total
  let vote := ratio x.directVote
  let yes := fun p => instructionIf (present && p)
  [yes (affiliateStatus x) "Related foreign export company.",
   yes (narrowAffiliate x) "Both restricted export tests met.",
   vote,ratio x.narrowReceipts,ratio x.narrowQualifiedAssets,
   yes (holdsFacilities x) "Majority-controlled facilities affiliate.",vote,
   yes x.exclusiveRealEstate "Exclusive real property function for the DISC.",
   yes (smallAffiliate x) "Qualifying minority investment.",ratio x.adjustedGroupVote,
   yes x.supportsExportReceipts "Ownership furthers qualified receipts."]
def manufacturedProduct (imported : Nat) : MadeForExport :=
  ⟨true,true,200,imported,.unrestricted,false,false,140⟩
def relatedExportOffice (owned : Nat) : ExportAffiliate :=
  ⟨⟨owned,100⟩,⟨owned,100⟩,true,⟨50,100⟩,⟨80,100⟩,true,true⟩
theorem two_ownership_routes :
    affiliateStatus (relatedExportOffice 9) ∧ !affiliateStatus (relatedExportOffice 10) ∧
    !affiliateStatus (relatedExportOffice 50) ∧ affiliateStatus (relatedExportOffice 51) ∧
    discProperty (manufacturedProduct 100) ∧ !discProperty (manufacturedProduct 101) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
