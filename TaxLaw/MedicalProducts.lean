import TaxLaw.Vending

namespace TaxLaw.Products
open Lean California SourceReading

inductive Device where
  | drug (usedAndRecognizedHuman preparationNotAlcohol : Bool)
  | suture | implant (permanentAssistingRemainsOrDissolves denture : Bool)
  | orthosis (wornSupportOrPart orthodontic : Bool)
  | footSupport (statutoryCustomBiomechanical integralBraceOrLeg : Bool)
  | prosthetic (wornAssistingOrPart earEyeOrDental : Bool)
  | artificialLimbOrEyeOrPart | infusion (programmedWornOrImplanted : Bool)
  | insulinOrSyringe | mammaryOrOstomy | other
  deriving Repr, ToJson, FromJson, DecidableEq

def medicinal : Device → Bool
  | .drug known ok => known && ok
  | .suture | .artificialLimbOrEyeOrPart | .insulinOrSyringe | .mammaryOrOstomy => true
  | .implant ok except | .orthosis ok except | .prosthetic ok except => ok && !except
  | .footSupport x y => x || y
  | .infusion good => good
  | .other => false

def orthoticOrProsthetic : Device → Bool
  | .orthosis .. | .footSupport .. | .prosthetic .. | .artificialLimbOrEyeOrPart => true
  | _ => false

inductive Furnished where
  | rx (authorized pharmacist lawful : Bool)
  | physicianDentistPodiatristOwnPatient | facility1250orClinic1200OnOrder
  | treatmentSaleToEnumeratedProfessionalOrFacility | stateLocalGovernmentTreatment
  | freeDrugs (manufacturerDistributor rxHumanOnly providerOrResearchCollege : Bool)
  | pharmacistOnDiabetesDirection | writtenPhysicianOrPodiatrist | otherwise
  deriving Repr, ToJson, FromJson

def given (p : Device) (r : Furnished) : Bool :=
  medicinal p && (p == .mammaryOrOstomy ||
    match r with
    | .rx a ph l => Retail.medicine true true (.prescription a ph l)
    | .pharmacistOnDiabetesDirection => p == .insulinOrSyringe
    | .writtenPhysicianOrPodiatrist => orthoticOrProsthetic p
    | .freeDrugs provider onlyRx receiver => provider && onlyRx && receiver
    | .otherwise => false
    | _ => true)

inductive Medical where
  | treatment (item : Device) (route : Furnished)
  | freeDrugPackagingOrIngredients (freeQualifyingRxHumanMedicine : Bool)
  | hemodialysis (item : Device) (patientOrder4050_7Or4227 : Bool)
  | mobility (wheelchairCrutchCaneWalkerOrPart physicianPersonal : Bool)
  | oxygen (deliverySystem physicianPersonal : Bool)
  | medicinalCannabis (product patientOrCaregiver presents11362_71 validGovernmentID : Bool)
  | tag (exempt23701 wornForDisabilityOrAllergy : Bool)
  deriving Repr, ToJson, FromJson

def medicalSection : Medical → String
  | .treatment .. | .freeDrugPackagingOrIngredients .. => "6369"
  | .hemodialysis .. => "6369.1" | .mobility .. => "6369.2"
  | .oxygen .. => "6369.5" | .medicinalCannabis .. => "6369.6" | .tag .. => "6371"

def medicalRelief : Medical → Bool
  | .treatment item via => given item via
  | .freeDrugPackagingOrIngredients qualified => qualified
  | .hemodialysis item order => medicinal item && order
  | .mobility good directed | .oxygen good directed => good && directed
  | .medicinalCannabis product p card govID => product && p && card && govID
  | .tag entity medical => entity && medical

def medicineRule (n : String) := direct (fun m => medicalSection m == n) medicalRelief
def medicine : Article "CA:6369" := ⟨medicineRule "6369"⟩
def identificationTag : Article "CA:6371" := ⟨medicineRule "6371"⟩
def dialysis : Article "CA:6369.1" := ⟨medicineRule "6369.1"⟩
def mobility : Article "CA:6369.2" := ⟨medicineRule "6369.2"⟩
def oxygen : Article "CA:6369.5" := ⟨medicineRule "6369.5"⟩
def medicalMarijuana : Article "CA:6369.6" := ⟨medicineRule "6369.6"⟩

theorem foot_rx (custom leg : Bool) :
    given (.footSupport custom leg) .writtenPhysicianOrPodiatrist = true ↔
       custom = true ∨ leg = true := by simp [given,medicinal,orthoticOrProsthetic]
theorem two_cards (product eligible mmid stateID : Bool) :
    medicalRelief (.medicinalCannabis product eligible mmid stateID) = true ↔
    product = true ∧ eligible = true ∧ mmid = true ∧ stateID = true := by simp [medicalRelief,and_assoc]

structure Modification where
  normallyQualified : Bool
  burn3901 : Bool
  partsUsedDirectly : Bool
  completeVehicleSoldToEligibleForPlacard : Bool
  attributableCents : Nat
  deriving Repr, ToJson, FromJson

def modified (date : Date) (price : Nat) (m : Modification) :=
  if m.normallyQualified || (m.burn3901 && 20200701 ≤ date.stamp && date.stamp < 20300701) then
    if m.partsUsedDirectly then price else
      if m.completeVehicleSoldToEligibleForPlacard then min price m.attributableCents else 0
  else 0
def vehicleAccess : Article "CA:6369.4" :=
  ⟨direct (fun p : Date × Nat × Modification => p.1.valid) (fun p => modified p.1 p.2.1 p.2.2)⟩

structure FacilityGift where
  purchase : Date
  acceptedOffer : Date
  acceptedSite : Date
  qualifying501c3OrBuilder : Bool
  necessaryIncorporatedGiftToSpecifiedCAMilitaryFacility : Bool
  retailerSubject : Bool
  certificateFurnishedAndRetained : Bool
  laterDiversion : Bool
def constructionExempt (x : FacilityGift) :=
  20190101 ≤ x.purchase.stamp && x.purchase.stamp < 20250101 &&
  x.acceptedOffer.stamp < x.purchase.stamp && x.purchase.stamp ≤ x.acceptedSite.stamp &&
  x.qualifying501c3OrBuilder && x.necessaryIncorporatedGiftToSpecifiedCAMilitaryFacility &&
  (!x.retailerSubject || x.certificateFurnishedAndRetained)
def expiredGift : Article "CA:6369.7" :=
  ⟨direct constructionExempt (fun c =>
    (true, c.laterDiversion && c.certificateFurnishedAndRetained,"If recaptured, purchaser owes tax with interest"))⟩

theorem no_new_gifts (s : FacilityGift) (later : 20250101 ≤ s.purchase.stamp) :
    constructionExempt s = false := by simp [constructionExempt,Nat.not_lt.mpr later]

end TaxLaw.Products
