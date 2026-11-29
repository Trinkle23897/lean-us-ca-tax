import TaxLaw.SameItemExamples
import TaxLaw.ApprovedLease
namespace TaxLaw.GoodsLaw
open Lean
deriving instance Repr,ToJson,FromJson for Shops.Portraits
def picturesReconciled (z : Shops.Portraits) :=
   z.othersReceivedFree ≤ z.produced && z.deliveredToOthers ≤ z.produced &&
    z.requiredMinimum ≤ z.produced && z.produced > 0
def artworks (z : Shops.Portraits) :=
  if picturesReconciled z then some (Shops.gathering z) else none
theorem two_eighty_percent_tests (z : Shops.Portraits) (v : Bool) :
    artworks z = some v ↔ picturesReconciled z ∧ Identifies
     (z.originalDrawingsAtSocialEventEntertainment ∧ z.presetPrice ∧
       3 ≤ z.requiredMinimum ∧ 80*z.produced ≤ 100*z.deliveredToOthers ∧
       80*z.produced ≤ 100*z.othersReceivedFree) v := by
   simp only [artworks];split
   · rw [Option.some.injEq,Bool.eq_iff_iff];simp [Shops.gathering,picturesReconciled,Identifies] at *;grind
   · grind
inductive PrintKind where
  | composedType | proof | impressedMat | pasteupMechanicalOrAssembly | other
  deriving DecidableEq,Repr,ToJson,FromJson
structure Printing where
  typographerFabricatesOrTransfersForPreparationOfPrintedMatter : Bool
  fabricationForOrTransferToPrinterPublisherForPrinting : Bool
  product : PrintKind
  deriving Repr,ToJson,FromJson
def excludedPrint (q : Printing) :=
  match q.product with
  | .composedType => q.typographerFabricatesOrTransfersForPreparationOfPrintedMatter
  | .impressedMat => q.fabricationForOrTransferToPrinterPublisherForPrinting
  | .proof => q.typographerFabricatesOrTransfersForPreparationOfPrintedMatter ||
     q.fabricationForOrTransferToPrinterPublisherForPrinting
  | _ => false
theorem assembly_not_covered (q : Printing) (v : Bool) :
   some (excludedPrint q) = some v ↔ Identifies
     ((q.typographerFabricatesOrTransfersForPreparationOfPrintedMatter ∧ q.product ∈ [PrintKind.composedType,.proof]) ∨
      (q.fabricationForOrTransferToPrinterPublisherForPrinting ∧ q.product ∈ [PrintKind.proof,.impressedMat])) v := by
   apply answers; cases j : q.product <;> simp [excludedPrint,j]

structure FilmCoop where
  producersAndDistributors : Nat
  partnershipForCostReductionThroughSharing : Bool
  pooledEquipmentStudioOrPersonnelToMemberForProduction : Bool
  transfersPropertyTitle : Bool
  deriving Repr,ToJson,FromJson
def producedJointly (q : FilmCoop) := q.producersAndDistributors ≥ 2 &&
    q.partnershipForCostReductionThroughSharing && q.pooledEquipmentStudioOrPersonnelToMemberForProduction &&
    !q.transfersPropertyTitle
theorem for_member_only (q : FilmCoop) (v : Bool) :
   some (producedJointly q) = some v ↔ Identifies
    (q.partnershipForCostReductionThroughSharing ∧ q.pooledEquipmentStudioOrPersonnelToMemberForProduction ∧
    1 < q.producersAndDistributors ∧ ¬q.transfersPropertyTitle) v := by
   apply answers;unfold producedJointly;grind

structure Film where
   motionPictureOrSyncedMaterials : Bool
   forExploitation : Bool
   privateNoncommercialWork : Bool
   fabricationForProductionOnAudiovisualMedium : Bool
   manufactureOrDuplicateReleasesForExhibition : Bool
   transferTitlePossessionOrRightsToAnyPart : Bool
   beforeGeneralExhibitionOrBroadcast : Bool
   transfereeOrAffiliateHasPriorExploitationRights : Bool
   rawStockReleasesOrPrivateVideoLease : Bool
   specialEffectsTitlesCreditsArtOrRecordingMedium : Bool
   deriving Repr,ToJson,FromJson
def workOnFilm (x : Film) := x.fabricationForProductionOnAudiovisualMedium && !x.manufactureOrDuplicateReleasesForExhibition
def exclusionAndConsumption (x : Film) :=
   let q := Shops.recorded ⟨x.motionPictureOrSyncedMaterials && x.forExploitation && !x.privateNoncommercialWork,
     workOnFilm x,x.transferTitlePossessionOrRightsToAnyPart,x.beforeGeneralExhibitionOrBroadcast,
     x.transfereeOrAffiliateHasPriorExploitationRights,x.rawStockReleasesOrPrivateVideoLease⟩
   (q,q && workOnFilm x && x.specialEffectsTitlesCreditsArtOrRecordingMedium)
def Production (x : Film) := x.fabricationForProductionOnAudiovisualMedium ∧ ¬x.manufactureOrDuplicateReleasesForExhibition
def AppliesToFilm (x : Film) :=
   x.motionPictureOrSyncedMaterials ∧ x.forExploitation ∧ ¬x.privateNoncommercialWork ∧
    ¬x.rawStockReleasesOrPrivateVideoLease
theorem qualified_film (x : Film) (v : Bool × Bool) :
    some (exclusionAndConsumption x) = some v ↔
    Identifies (AppliesToFilm x ∧
       (Production x ∨ (x.transferTitlePossessionOrRightsToAnyPart ∧
          (x.beforeGeneralExhibitionOrBroadcast ∨ x.transfereeOrAffiliateHasPriorExploitationRights)))) v.1 ∧
    Identifies (AppliesToFilm x ∧ Production x ∧ x.specialEffectsTitlesCreditsArtOrRecordingMedium) v.2 := by
   rw [Option.some.injEq,Prod.ext_iff,Bool.eq_iff_iff (b:=v.1),Bool.eq_iff_iff (b:=v.2)]
   simp [exclusionAndConsumption,workOnFilm,Shops.recorded,Identifies,Production,AppliesToFilm];grind
end TaxLaw.GoodsLaw
