import TaxLaw.TaxableRemainder
import TaxLaw.LoanExempt
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products
deriving instance Repr,ToJson,FromJson for Museum, Owner, Permanent, Exhibit

structure ArtCollection where
 originalVisualWork : Bool
 acquisition : Owner
 belongsToPermanentCollection : Bool
 location : Permanent
 leaseTermIfPublicLeaseYears : Option Nat
 publicOrNonprofitClaims : Bool
 prescribedSufficientRecords : Bool
 purchaseDatePriceFirstImportDisplayDatesAndSitesRecorded : Bool
 deriving Repr,ToJson,FromJson

def publicAccess (x : ArtCollection) :=
 x.belongsToPermanentCollection && housed x.location && x.leaseTermIfPublicLeaseYears.all (·≥35)
def collectionEvidence (x : ArtCollection) :=
 x.prescribedSufficientRecords && x.purchaseDatePriceFirstImportDisplayDatesAndSitesRecorded

structure CollectionStatus where
 grantConditions : Bool
 recordsRequired : Bool
 missingRequiredRecords : Bool
 deriving Repr,ToJson,DecidableEq

def displayRight (x : ArtCollection) : CollectionStatus :=
 ⟨x.originalVisualWork && canBuy x.acquisition && publicAccess x,x.publicOrNonprofitClaims,
  x.publicOrNonprofitClaims && !collectionEvidence x⟩

theorem permanent_art_and_records (x : ArtCollection) (v : CollectionStatus) :
 some (displayRight x)=some v ↔
   (v.grantConditions ↔ x.originalVisualWork ∧ canBuy x.acquisition ∧ publicAccess x) ∧
   (v.recordsRequired=x.publicOrNonprofitClaims) ∧
   (v.missingRequiredRecords ↔ v.recordsRequired ∧ ¬collectionEvidence x) := by
 cases v;simp [displayRight];grind

theorem loaned_public_art (v total months : Nat) :
 housed (.nonprofitLoans true v total months) ↔
  0<total ∧ v≤total ∧ 20*v≥17*total ∧ 24≤months ∧ months≤36 := by
 simp [housed];grind

def travelingShow (months : Nat) : ArtCollection :=
 ⟨true,.nonprofit23701d true 20 35,true,.nonprofitLoans true 850000 1000000 months,none,true,true,true⟩

/-- Here the display predicate includes museum-piece value, exclusive
display, and no ordinary operating equipment. A §6366.4 temporary
sprung structure used for exhibit housing has its own branch. -/
structure GalleryGoods where
 facts : Exhibit
 sprungStructureForExclusiveTemporaryExhibitHousing : Bool
 deriving Repr,ToJson,FromJson

def nonprofitMuseumDisplay (g : Exhibit) :=
 g.site.governmentOr23701dRegularlyOpen && qualifiesMuseum g.site
def twoMuseums (g : GalleryGoods) :=
 g.facts.sanDiegoAirSpaceOrCaliforniaScience && nonprofitMuseumDisplay g.facts &&
    (g.facts.pieceOnlyForDisplay || g.sprungStructureForExclusiveTemporaryExhibitHousing)
def replacesLostArt (g : Exhibit) :=
 (g.publicArtCollectionFree || nonprofitMuseumDisplay g) &&
   g.pieceOnlyForDisplay && g.replacingPhysicalCalamityLossWithin3Years
def balanceOfLoss (g : Exhibit) := g.destroyedValue-g.priorClaims

def exhibitAllowance (science : Bool) (g : GalleryGoods) :=
 if science then if twoMuseums g then g.facts.purchase else 0
 else replacementArt g.facts

theorem public_gallery_ceiling (science : Bool) (g : GalleryGoods) (v : Nat) :
 some (exhibitAllowance science g)=some v ↔
 v=(if science then (if twoMuseums g then g.facts.purchase else 0)
    else if replacesLostArt g.facts then min (balanceOfLoss g.facts) g.facts.purchase else 0) := by
 cases science <;> simp [exhibitAllowance,replacementArt,replacesLostArt,nonprofitMuseumDisplay,
   balanceOfLoss,Nat.min_comm] <;> grind

def recovered (structureOnly : Bool) : GalleryGoods :=
 ⟨⟨⟨false,6,false,true⟩,false,!structureOnly,true,true,2000000,1950000,90000⟩,structureOnly⟩

/- §6403 uses only the access definition in §6366.4(c). -/
structure InKindDonation where
 sellerToCalifornia170b1A : Bool
 isMuseum : Bool
 nonprofit : Bool
 venue : Museum
 giftUsedExclusivelyForMuseumDisplay : Bool
 deriving Repr,ToJson,FromJson

def eligibleDonation (x : InKindDonation) :=
 Shops.eligibleDonee ⟨x.sellerToCalifornia170b1A,x.isMuseum,x.nonprofit && qualifiesMuseum x.venue,
                      x.giftUsedExclusivelyForMuseumDisplay⟩

theorem museum_donation (x : InKindDonation) (v : Bool) :
 some (eligibleDonation x)=some v ↔
 (v ↔ x.sellerToCalifornia170b1A ∧ (x.isMuseum → x.nonprofit ∧ x.giftUsedExclusivelyForMuseumDisplay ∧
    (x.venue.freeToSegment ∨ x.venue.significantSpaceFree ∨ x.venue.freeHoursEachOpenMonth≥6))) := by
 simp [eligibleDonation,Shops.eligibleDonee,qualifiesMuseum];grind

def donatedArt (hours : Nat) : InKindDonation := ⟨true,true,true,⟨false,hours,false,true⟩,true⟩
end TaxLaw.SaleExemptionsLaw
