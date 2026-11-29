import TaxLaw.VendorClass
namespace TaxLaw.GoodsLaw
open Lean
inductive AnimalItem where
  | legend | pillOrCapsuleNotVitamin | liquidMedication | injected | ointment | vaccine
  | intravenous | soap (veterinarianOnly : Bool)
  | vitamin | shampoo | petOrPrescriptionFood | artificialDiet | fleaSprayOrPowder
  | other (intendedAndCommonlyRecognizedAnimalMedicalUse : Bool)
  deriving Repr,ToJson,FromJson,DecidableEq
def animalDrug : AnimalItem → Bool
  | .shampoo | .vitamin | .petOrPrescriptionFood | .artificialDiet | .fleaSprayOrPowder => false
  | .soap y | .other y => y
  | _ => true
def ByVeterinarian (x : AnimalItem) :=
   x ∈ [AnimalItem.legend,.pillOrCapsuleNotVitamin,.liquidMedication,.injected,.ointment,.vaccine,
                                    .intravenous,.soap true,.other true]
theorem animal_exclusions (x : AnimalItem) : animalDrug x ↔ ByVeterinarian x := by
   cases x <;> simp [animalDrug,ByVeterinarian]
inductive Provider where
  | optometrist | physicianSurgeon | pharmacist | registeredOptician | veterinarian
  | chiropractor | podiatrist | hearingAidDispenser | dot | other
  deriving Repr,ToJson,FromJson,DecidableEq
inductive Item where
  | ophthalmic (replacementLensDispensedUnder4124 : Bool)
  | animalMedication (k : AnimalItem)
  | vitamin | mineral | supplement | orthotic
  | prostheticFootOrInlay | hearingAid | passengerTransportVehicle | other
  deriving Repr,ToJson,FromJson,DecidableEq
structure Visit where
   who : Provider
   currentLicenseOrRegistration : Bool
   item : Item
   usedOrFurnishedInRelevantProfessionalServices : Bool
   soldFurnishedOrDispensedAsSpecified : Bool
   saleAndLeasebackUnderGov14060 : Bool
   deriving Repr,ToJson,FromJson
inductive Practice where
   | eye | vet | chiropractic | foot | hearing | transit
def consumer (p : Practice) (v : Visit) : Bool :=
    let furnished := v.soldFurnishedOrDispensedAsSpecified && v.currentLicenseOrRegistration
    let services := v.usedOrFurnishedInRelevantProfessionalServices && v.currentLicenseOrRegistration
    match p,v.item with
     | .eye,.ophthalmic lens =>
       (services && (v.who == .optometrist || v.who == .physicianSurgeon)) ||
       (furnished && (v.who == .registeredOptician || (v.who == .pharmacist && lens)))
     | .vet,.animalMedication k => services && v.who == .veterinarian && animalDrug k
     | .chiropractic,i => services && v.who == .chiropractor &&
                           [Item.vitamin,.mineral,.supplement,.orthotic].contains i
     | .foot,.prostheticFootOrInlay => services && v.who == .podiatrist
     | .hearing,.hearingAid => furnished && v.who == .hearingAidDispenser
     | .transit,.passengerTransportVehicle => v.who == .dot && v.saleAndLeasebackUnderGov14060
     | _,_ => false
def InsteadOfRetailer (p : Practice) (v : Visit) : Prop :=
   let work := v.currentLicenseOrRegistration ∧ v.usedOrFurnishedInRelevantProfessionalServices
   let filled := v.currentLicenseOrRegistration ∧ v.soldFurnishedOrDispensedAsSpecified
   match p with
    | .eye => ∃ b, v.item = .ophthalmic b ∧
        ((v.who = .pharmacist ∧ b ∧ filled) ∨ (v.who = .registeredOptician ∧ filled) ∨
         (work ∧ (v.who = .optometrist ∨ v.who = .physicianSurgeon)))
    | .vet => work ∧ v.who = .veterinarian ∧ ∃ k, v.item = .animalMedication k ∧ ByVeterinarian k
    | .chiropractic => work ∧ v.who = .chiropractor ∧ v.item ∈ [Item.vitamin,.mineral,.supplement,.orthotic]
    | .foot => work ∧ v.who = .podiatrist ∧ v.item = .prostheticFootOrInlay
    | .hearing => filled ∧ v.who = .hearingAidDispenser ∧ v.item = .hearingAid
    | .transit => v.who = .dot ∧ v.item = .passengerTransportVehicle ∧ v.saleAndLeasebackUnderGov14060
theorem specific_product_only (p : Practice) (q : Visit) (r : Bool) :
   some (consumer p q) = some r ↔ Identifies (InsteadOfRetailer p q) r := by
    apply answers;cases p <;> cases h : q.item <;>
       simp [InsteadOfRetailer,consumer,h,animal_exclusions] <;> grind
structure Imaging where
   producesXrayFilmOrPhotograph : Bool
   humanMedicalOrDentalDiagnosis : Bool
   exclusivelyCosmetic : Bool
   deriving Repr,ToJson,FromJson
def consumesSupplies (x : Imaging) :=
    x.producesXrayFilmOrPhotograph && x.humanMedicalOrDentalDiagnosis && !x.exclusivelyCosmetic
theorem imaging_materials (x : Imaging) (r : Bool) :
   some (consumesSupplies x) = some r ↔
      Identifies (x.producesXrayFilmOrPhotograph ∧ x.humanMedicalOrDentalDiagnosis ∧ ¬x.exclusivelyCosmetic) r :=
   answers _ _ _ (by simp [consumesSupplies,and_assoc])
end TaxLaw.GoodsLaw
