import TaxLaw.SchoolAndCharitySales
import TaxLaw.PublicCollectionsAndDisplay
import TaxLaw.EducationalLoansAndDonations

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
inductive CollectionParty where
  | stateOrLocal
  | nonprofitOperatingPublicMuseumByGovernmentContract (site : Products.Museum)
  | nonprofit23701d (museumRunByPurchaserOrAnother23701d : Bool) (site : Products.Museum) (hours weeks : Nat)
  | other
  deriving Repr, ToJson, FromJson
def buyingArt : CollectionParty → Option Products.Owner
  | .stateOrLocal => some .publicEntity
  | .nonprofitOperatingPublicMuseumByGovernmentContract m =>
    if Products.qualifiesMuseum m then some .nonprofitGovernmentContract else none
  | .nonprofit23701d op m h w => some (.nonprofit23701d (op && Products.qualifiesMuseum m) h w)
  | .other => none
def leasingMuseum (p : CollectionParty) :=
  !(p matches .stateOrLocal) && (buyingArt p).any Products.canBuy
inductive CollectionDeal where
  | bought (p : CollectionParty)
  | gift (p : CollectionParty) (deliveredByRetailerAsBuyerDirected transferredWrittenTitle : Bool)
  | leased (fromParty toParty : CollectionParty) (years : Nat)
  deriving Repr, ToJson, FromJson
def dealerRole : CollectionDeal → Option Products.Owner
  | .bought p => buyingArt p
  | .gift p d w => some (.donated d w ((buyingArt p).any Products.canBuy))
  | .leased a b n => some (.leased (leasingMuseum a && leasingMuseum b) n)

structure PermanentPiece where
  acquisition : CollectionDeal
  originalVisualWork : Bool
  inPermanentCollection : Bool
  destination : Products.Permanent
  publicLeaseYears : Option Nat
  claimantPublicOrNonprofit : Bool
  boardFormsSubstantiateClaim : Bool
  purchaseCostAndDatesOfPurchaseImportAndDisplaysWithLocations : Bool
  deriving Repr, ToJson, FromJson
def artEvidence (p : PermanentPiece) : ArtCollection :=
  ⟨p.originalVisualWork,(dealerRole p.acquisition).getD (.donated false false false),
   p.inPermanentCollection,p.destination,p.publicLeaseYears,p.claimantPublicOrNonprofit,
   p.boardFormsSubstantiateClaim,p.purchaseCostAndDatesOfPurchaseImportAndDisplaysWithLocations⟩
def freeAdmissionRows (m : Option Products.Museum) :=
  [retailCriterion (m.any (·.significantSpaceFree)),retailCriterion (m.any (fun q => q.freeHoursEachOpenMonth ≥ 6)),
   retailCriterion (m.any (·.freeToSegment))]
def artCollectionRows (src : String) (p : PermanentPiece) : Plan RegionalEffect :=
  let q := artEvidence p
  let c := displayRight q
  let owner := q.acquisition
  let deal := fun b => retailCriterion (Products.canBuy owner && b)
  let place := q.location
  let site := match place with | .museum m => some m | _ => none
  let atSite := fun b => retailCriterion (Products.housed place && b)
  let lease := match owner with | .leased _ years => some years | _ => p.publicLeaseYears
  ⟨src,[retailExempt c.grantConditions,deal (owner matches .publicEntity),deal (owner matches .nonprofitGovernmentContract),
    deal (owner matches .nonprofit23701d ..),deal (owner matches .donated ..),deal (owner matches .leased ..),
    retailCriterion (publicAccess q),atSite site.isSome,atSite (place matches .nonprofitLoans ..),
    atSite (place matches .governmentPublicArt ..),retailCriterion p.originalVisualWork,
    retailCriterion (site.any Products.qualifiesMuseum)] ++ freeAdmissionRows site ++
    [retailCriterion (lease.any (· ≥ 35)),
     regionalRow c.recordsRequired "Keep prescribed substantiation including price, purchase, import and display dates and sites." ++
       seek c.missingRequiredRecords "Obtain missing records."]⟩

structure GalleryReplacement where
  site : Products.Museum
  stateOrLocalPurchasedForFreePublicCollection : Bool
  museumPiece : Bool
  exclusivelyForDisplayThere : Bool
  replacesPhysicalDestruction : Bool
  disaster : Date
  bought : Date
  destroyedValueOnDisasterDay : Nat
  priorExemptions : Nat
  price : Nat
  deriving Repr, ToJson, FromJson
def galleryTimely (g : GalleryReplacement) :=
  g.disaster.valid && g.bought.valid && Procedure.withinMonths g.disaster 36 g.bought
def galleryReplacement (g : GalleryReplacement) : Products.Exhibit :=
  ⟨g.site,g.stateOrLocalPurchasedForFreePublicCollection,g.museumPiece && g.exclusivelyForDisplayThere,
   false,g.replacesPhysicalDestruction && galleryTimely g,g.destroyedValueOnDisasterDay,g.priorExemptions,g.price⟩
def galleryRows (src : String) (p : GalleryReplacement) : Plan RegionalEffect :=
  let x := galleryReplacement p
  let a := retailCriterion
  let eligible := replacesLostArt x
  ⟨src,[regionalRow eligible "Exempt sale and use base within remaining disaster limit." ++
      regionalAmount eligible (Products.replacementArt x),
    a p.replacesPhysicalDestruction,a p.exclusivelyForDisplayThere,
    a (galleryTimely p) ++ dueOn p.disaster.valid (Procedure.months p.disaster 36),
    regionalAmount eligible (balanceOfLoss x) ++ seek (x.priorClaims > x.destroyedValue) "Reconcile prior claims.",
    a p.museumPiece,a (x.publicArtCollectionFree || Products.qualifiesMuseum x.site)] ++
    freeAdmissionRows (some x.site) ++ [a x.publicArtCollectionFree]⟩
def exhibitRows (src : String) (g : GalleryGoods) : Plan RegionalEffect :=
  let x := g.facts
  ⟨src,[retailExempt (twoMuseums g) ++ regionalAmount (twoMuseums g) (exhibitAllowance true g),
    retailCriterion (x.pieceOnlyForDisplay || g.sprungStructureForExclusiveTemporaryExhibitHousing),
    retailCriterion (Products.qualifiesMuseum x.site)] ++ freeAdmissionRows (some x.site) ++
    [retailCriterion x.sanDiegoAirSpaceOrCaliforniaScience]⟩

def classroomRows (src : String) (q : Shops.Lend) : Plan RegionalEffect :=
  let e := fun kind => regionalRow (q.byRetailer && q.program == kind) "Retailer's loan exempt from use tax."
  let day := q.otherUseBesidesSaleRetentionDemoDisplay
  let due := (classroomUse q).any Option.isSome
  ⟨src,[e .districtEducational,e .vehicleForApprovedTeacherPreparationOnlyAtUCOrCSU,
    e .vehicleForApprovedAccreditedPrivateSecondaryDriverClassOnly,e .vehicleSpecialInstructionForDisabledVeteransAtEligibleFacility,
    regionalRow due "Chapter 3 use taxable at first other use on price paid by retailer." ++
      startsOn due (day.getD ⟨0,1,1⟩) ++ regionalAmount due q.retailerCost ++
      seek (eligibleCourse q && !(day.all Date.valid)) "Confirm date of first other use."]⟩

def visitingArt (months : Nat) : PermanentPiece :=
  ⟨.bought (.nonprofit23701d true ⟨false,6,false,true⟩ 20 35),true,true,(travelingShow months).location,none,true,true,true⟩
def newGallery : GalleryReplacement :=
  ⟨⟨false,6,false,true⟩,false,true,true,true,⟨2024,2,29⟩,⟨2027,2,28⟩,2000000,1950000,90000⟩
def schoolCamera : Shops.Lend := ⟨true,.districtEducational,some ⟨2025,5,1⟩,20000⟩
theorem permanent_display_and_loss_limit :
    (displayRight (artEvidence (visitingArt 23))).grantConditions = false ∧
    (displayRight (artEvidence (visitingArt 24))).grantConditions = true ∧
    Products.replacementArt (galleryReplacement newGallery) = 50000 ∧
    Products.replacementArt (galleryReplacement {newGallery with bought := ⟨2027,3,1⟩}) = 0 ∧
    exhibitAllowance true (recovered true) = 90000 ∧
    classroomUse schoolCamera = some (some (20250501,20000)) := by decide +kernel
end TaxLaw.StateProcedureLaw
