import TaxLaw.ItemizedSalesMeasure

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

def excludedTransfer (yes : Bool) := regionalRow yes "Outside sale and purchase."
def printTransferRows (src : String) (p : GoodsLaw.Printing) : Plan RegionalEffect :=
  ⟨src,[excludedTransfer (GoodsLaw.excludedPrint p),
    regionalRow (p.product == .pasteupMechanicalOrAssembly) "Composite incorporating proof ineligible."]⟩
def drawingRows (src : String) (p : Shops.Portraits) : Plan RegionalEffect :=
  let answer := GoodsLaw.artworks p
  let row := fun b => regionalRow (answer.isSome && b)
  ⟨src,[excludedTransfer (answer == some true) ++ seek answer.isNone "Check production and distribution.",
    row (5*p.deliveredToOthers ≥ 4*p.produced) "Substantially all delivered to others.",
    row (5*p.othersReceivedFree ≥ 4*p.produced) "Substantially all received by others free of charge.",
    row p.presetPrice "Preset fee.",row (p.requiredMinimum ≥ 3) "At least three required.",
    regionalRow true "Each distribution threshold is at least eighty percent."]⟩
def zooTransferRows (src : String) (p : GoodsLaw.ZooTransfer) : Plan RegionalEffect :=
  let row := regionalRow
  let each := fun (test : Shops.Zoo → Bool) =>
    row (test p.seller) "Seller qualifies." ++ row (test p.buyer) "Buyer qualifies."
  ⟨src,[excludedTransfer (GoodsLaw.zoological .excludedTransfer p),
    row (GoodsLaw.endangered p) "Protected species here and under §6366.5.",
    row (p.onCitesAppendix.any (fun n => 1 ≤ n && n ≤ 3)) "Listed on CITES I, II or III.",
    row p.listedEndangeredOrThreatenedByUSFWS "Federal endangered or threatened listing.",
    each Shops.society,each (·.charitableEducationScience501c3),each (·.governmentPark)]⟩
inductive FilmDelivery where
  | production | rawStock | releasePrintsOrTapes | privateVideoRental
  deriving DecidableEq, Repr, ToJson, FromJson
def screenTransferRows (src : String) (p : GoodsLaw.Film × FilmDelivery) : Plan RegionalEffect :=
  let x := {p.1 with rawStockReleasesOrPrivateVideoLease := p.1.rawStockReleasesOrPrivateVideoLease || p.2 != .production}
  let eligible := x.motionPictureOrSyncedMaterials && x.forExploitation && !x.privateNoncommercialWork
  let transfers := eligible && x.transferTitlePossessionOrRightsToAnyPart && !x.rawStockReleasesOrPrivateVideoLease
  let answer := GoodsLaw.exclusionAndConsumption x
  let row := regionalRow
  ⟨src,[excludedTransfer answer.1,
    row (answer.1 && GoodsLaw.workOnFilm x) "Qualified services excluded." ++
      row answer.2 "Service provider consumes specified art, models and recording media even if title passes.",
    excludedTransfer (transfers && (x.beforeGeneralExhibitionOrBroadcast || x.transfereeOrAffiliateHasPriorExploitationRights)),
    row (transfers && x.beforeGeneralExhibitionOrBroadcast) "Before general exhibition or broadcast.",
    row (transfers && x.transfereeOrAffiliateHasPriorExploitationRights) "Transferee holds exploitation rights obtained beforehand.",
    row true "Statutory definitions.",
    row x.motionPictureOrSyncedMaterials "Audiovisual work including constituent or synchronized physical material at any stage.",
    row x.fabricationForProductionOnAudiovisualMedium "Production includes work before and after principal photography.",
    row eligible "Qualified motion picture, including adaptations and publicity works.",
    row (eligible && GoodsLaw.workOnFilm x) "Qualified fabrication, excluding release-print or duplication work.",
    row x.transferTitlePossessionOrRightsToAnyPart "Transfer includes conditional changes of title or possession.",
    row x.transferTitlePossessionOrRightsToAnyPart "Includes production and exploitation rights to any part.",
    row x.forExploitation "Any phase or medium of exploitation.",
    row x.rawStockReleasesOrPrivateVideoLease "Subdivision (a) barred.",
    row (p.2 == .rawStock) "Raw film or tape stock.",
    row (p.2 == .releasePrintsOrTapes) "Exhibition or broadcast copies.",
    row (p.2 == .privateVideoRental) "Private video rental under §§6006 and 6010."]⟩
def studioService : GoodsLaw.Film := ⟨true,true,false,true,false,true,true,false,false,true⟩

def projectLeaseRows (src : String) (later : Bool) (p : Shops.Project) : Plan RegionalEffect :=
  let a := GoodsLaw.planLease later p
  let qualifies := a.any (·.2.2)
  let first := excludedTransfer (qualifies && p.leaseOrTransferToParticipant) ++
    seek a.isNone "Check October 2025 or January 2028 operative version."
  if later then ⟨src,[first ++ regionalRow a.isSome "Project and party under PRC §26003(a)(7)(B) and (6)(B).",
    startsOn true ⟨2028,1,1⟩]⟩
  else ⟨src,[first,excludedTransfer (qualifies && p.toContractorIntegralConstructionForParty),
    regionalRow a.isSome "Use PRC §26003(a)(8)(B) and (7)(B). Contractor provision beginning September 21, 2018.",
    dueOn true ⟨2027,12,31⟩]⟩
def pollutionProjectRows (src : String) (p : Date × Shops.Pollution) : Plan RegionalEffect :=
  let a := GoodsLaw.pollution p
  ⟨src,[excludedTransfer (a == some true) ++ seek a.isNone "Verify 2026 effective date.",
    regionalRow p.2.division27AndAlso1999Definition "Division 27 and 1999 project or facility definition met.",
    regionalRow (p.2.refundsOutsideBonds && p.2.authorityFindsQualified) "Specified outside refinancing excluded from relief."]⟩
def pawnRows (src : String) (p : Shops.Pawn) : Plan RegionalEffect :=
  let a := GoodsLaw.redemption p
  let ok := a.isSome
  let small := p.loanCents < 250000
  let row := regionalRow
  ⟨src,[excludedTransfer (a == some true) ++ seek (!ok) "Check vesting and retransfer dates.",
    dueOn ok (Procedure.months p.vested 6),
    regionalAmount ok (Shops.mayCharge p),
    regionalAmount (ok && small) p.statutoryChargesAndInterestToTransfer,
    regionalAmount (ok && !small) p.lastContractRateChargesAndInterestToTransfer,
    row p.originalSalesTaxDocumented "Evidence of original sales tax payment.",
    row true "Financial Code definitions.",
    row p.fromPawnbrokerToOriginalPledgorAfter21201 "Pawnbroker under §21000.",
    row p.fromPawnbrokerToOriginalPledgorAfter21201 "Vested property under §21002(b).",
    dueOn true ⟨2031,12,31⟩]⟩
def backsRows (src : String) (p : Shops.SaleBack) : Plan RegionalEffect :=
  let a := GoodsLaw.backs p
  ⟨src,[regionalRow (a.any Option.isSome) "Initial title transfer and leaseback excluded." ++
      seek a.isNone "Verify first use and execution dates.",
    regionalRow p.sameOwnerAndTaxPaidOnPurchase "Same owner with tax paid at acquisition.",
    dueOn p.firstFunctionalUse.valid (plusDays 90 p.firstFunctionalUse),
    regionalRow (a == some (some true)) "Transfer to lessee at termination included.",
    startsOn true ⟨1991,1,1⟩]⟩
def pawnTicket : Shops.Pawn := ⟨true,⟨2026,8,31⟩,⟨2027,2,28⟩,249999,215000,9000,12500,224000,true⟩
def projectDelivery (later : Bool) : Shops.Project := ⟨⟨if later then 2028 else 2027,10,1⟩,true,false,true⟩
theorem sales_transfer_exceptions :
    GoodsLaw.artworks ⟨true,true,3,5,4,4⟩ = some true ∧
    GoodsLaw.artworks ⟨true,true,3,5,4,3⟩ = some false ∧
    (GoodsLaw.backs ⟨⟨2025,1,1⟩,⟨2025,4,1⟩,true,true⟩).any Option.isSome = true ∧
    GoodsLaw.backs ⟨⟨2025,1,1⟩,⟨2025,4,2⟩,true,true⟩ = some none ∧
    GoodsLaw.redemption pawnTicket = some true ∧ GoodsLaw.redemption {pawnTicket with loanCents := 250000} = some false ∧
    GoodsLaw.planLease false (projectDelivery false) = some (8,7,true) ∧
    GoodsLaw.planLease true (projectDelivery true) = some (7,6,false) := by decide +kernel
end TaxLaw.StateProcedureLaw
