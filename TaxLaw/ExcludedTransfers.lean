import TaxLaw.FactoryHousing
namespace TaxLaw.Shops
open SourceReading Lean
def excluded {α : Type} (test : α → Bool) := direct test (fun _ => "excluded from sale and purchase")
def typesetter : Article "CA:6010.3" :=
  ⟨excluded (fun v : Bool × Bool × Bool =>
    let (typeOrProofByTypographerForPrint,proofOrMatForAndToPrinterOrPublisher,mechanicalAssembly) := v
    (typeOrProofByTypographerForPrint || proofOrMatForAndToPrinterOrPublisher) && !mechanicalAssembly)⟩
structure Portraits where
  originalDrawingsAtSocialEventEntertainment : Bool
  presetPrice : Bool
  requiredMinimum : Nat
  produced : Nat
  deliveredToOthers : Nat
  othersReceivedFree : Nat
def gathering (p : Portraits) :=
  p.originalDrawingsAtSocialEventEntertainment && p.presetPrice && p.requiredMinimum ≥ 3 &&
    p.produced ≥ p.requiredMinimum && p.deliveredToOthers ≤ p.produced &&
    p.othersReceivedFree ≤ p.produced && 5*p.deliveredToOthers ≥ 4*p.produced && 5*p.othersReceivedFree ≥ 4*p.produced
def sketches : Article "CA:6010.30" := ⟨excluded gathering⟩
def pooledFilm : Article "CA:6010.4" :=
  ⟨excluded (fun q : Nat × Bool × Bool =>
    let (producersDistributors,partnershipSharesEquipmentStudioPersonnelForMemberProductions,transfersTitle) := q
    producersDistributors ≥ 2 && partnershipSharesEquipmentStudioPersonnelForMemberProductions && !transfersTitle)⟩
def animal : Article "CA:6010.40" :=
  ⟨direct (fun q : Bool × Bool × Bool => (q.1 || q.2.1) && q.2.2)
     (fun _ => "shelter or qualifying welfare nonprofit: pet and related service charges excluded")⟩
structure Zoo where
  charitableEducationScience501c3 : Bool
  governmentPark : Bool
  memberAZA : Bool
def society (z : Zoo) := z.charitableEducationScience501c3 || z.governmentPark
def exchange (z y : Zoo) :=
  (society z && (society y || y.memberAZA)) || (society y && z.memberAZA)
def wild : Article "CA:6010.50" :=
  ⟨excluded (fun v : Bool × Zoo × Zoo => v.1 && exchange v.2.1 v.2.2)⟩
theorem both_directions (x y : Zoo) : exchange x y = exchange y x := by unfold exchange; grind
structure Picture where
  meantForExploitationNotPrivate : Bool
  fabricationOnAudiovisualEmbodiment : Bool
  partOrRightsChangedHands : Bool
  beforeGeneralExhibition : Bool
  heldRightsBeforeIncludingAffiliates : Bool
  rawStockOrReleaseForExhibitionOrPrivateRental : Bool
def recorded (x : Picture) :=
  x.meantForExploitationNotPrivate && !x.rawStockOrReleaseForExhibitionOrPrivateRental &&
  (x.fabricationOnAudiovisualEmbodiment ||
    (x.partOrRightsChangedHands && (x.beforeGeneralExhibition || x.heldRightsBeforeIncludingAffiliates)))
def motionPicture : Article "CA:6010.6" :=
  ⟨direct recorded (fun q => ("excluded",q.fabricationOnAudiovisualEmbodiment))⟩
structure SaleBack where
  firstFunctionalUse : Date
  saleAndLeaseBack : Date
  sameOwnerAndTaxPaidOnPurchase : Bool
  returnsTitleAtTermination : Bool
def qualifiesBack (x : SaleBack) :=
  x.sameOwnerAndTaxPaidOnPurchase && x.firstFunctionalUse.valid && x.saleAndLeaseBack.valid &&
    civilDay x.firstFunctionalUse ≤ civilDay x.saleAndLeaseBack &&
    civilDay x.saleAndLeaseBack ≤ civilDay x.firstFunctionalUse+90
def soldBack : Article "CA:6010.65" :=
  ⟨direct qualifiesBack (fun x => if x.returnsTitleAtTermination then "included" else "excluded")⟩
def rentalDespiteTax : Article "CA:6010.7" :=
  ⟨direct (fun x : Bool × Bool × Nat => x.1) (fun (_,_,chemicalToiletRent) => chemicalToiletRent)⟩
theorem fourth_free :
    gathering ⟨true,true,3,5,4,3⟩ = false ∧
    gathering ⟨true,true,3,5,4,4⟩ = true := by decide +kernel
end TaxLaw.Shops
