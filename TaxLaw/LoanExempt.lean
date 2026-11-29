import TaxLaw.CarrierCargo
namespace TaxLaw.Shops
open SourceReading
structure Donate where
  fromSellerToCalifornia170b1A : Bool
  museum : Bool
  qualifies6366_4c : Bool
  exclusivelyDisplayed : Bool
  deriving Lean.ToJson, Lean.FromJson, Repr
def eligibleDonee (d : Donate) := d.fromSellerToCalifornia170b1A &&
  (!d.museum || (d.qualifies6366_4c && d.exclusivelyDisplayed))
def localGift : Article "CA:6403" := ⟨free eligibleDonee⟩
inductive Loan where
  | districtEducational
  | vehicleForApprovedTeacherPreparationOnlyAtUCOrCSU
  | vehicleForApprovedAccreditedPrivateSecondaryDriverClassOnly
  | vehicleSpecialInstructionForDisabledVeteransAtEligibleFacility
  | other
  deriving DecidableEq
structure Lend where
  byRetailer : Bool
  program : Loan
  otherUseBesidesSaleRetentionDemoDisplay : Option Date
  retailerCost : Nat
def classroom : Article "CA:6404" :=
  ⟨direct (fun q : Lend => q.byRetailer && q.program != .other)
    (fun x => (0,x.otherUseBesidesSaleRetentionDemoDisplay.map (fun t => (t,x.retailerCost))))⟩
structure Chapter where
  charitable214InformationWork : Bool
  nationalOfficeOrSiblingOfSame : Bool
  purchasedMedicalLiterature : Bool
  nationalAndBoughtOrSoldMaterialsOrInsigniaRoutinelyWithSafetyClasses : Bool
def materials (q : Chapter) := q.charitable214InformationWork && q.nationalOfficeOrSiblingOfSame
def medicalLiterature : Article "CA:6408" :=
  ⟨free (fun q => materials q && q.purchasedMedicalLiterature)⟩
def chapterClasses : Article "CA:6409" :=
  ⟨free (fun q => materials q && q.nationalAndBoughtOrSoldMaterialsOrInsigniaRoutinelyWithSafetyClasses)⟩
structure MedicalDonation where
  year : Nat
  licensedRetailerGiftToStatutoryPatientOrLicenseeForOnwardGift : Bool
  requiredWrittenCertificationMet : Bool
  goodFaith : Bool
  licenseeUsesDifferently : Bool
  licenseeSimilarProductCost : Nat
def freeDonation : Article "CA:6414" :=
  ⟨direct (fun q : MedicalDonation =>
      q.year < 2030 && q.licensedRetailerGiftToStatutoryPatientOrLicenseeForOnwardGift &&
      q.requiredWrittenCertificationMet)
    (fun q => (7,q.goodFaith,if q.licenseeUsesDifferently then q.licenseeSimilarProductCost else 0,
                              q.licenseeUsesDifferently))⟩
theorem display_required (x : Donate) (m : x.museum) (off : x.exclusivelyDisplayed = false) :
    eligibleDonee x = false := by simp [eligibleDonee,m,off]
end TaxLaw.Shops
