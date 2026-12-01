import TaxLaw.CheckCorporateRelief

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

structure CollectionContainers where
  exemptProductUnder33 : Bool
  containerUsedForCollectionOrStorage : Bool
  itemOfIntegralInterconnectedCollectionOrPackUnit : Bool
  soldToPlasmapheresisCenterOrBloodBank : Bool
  collectedProductSoldWithContainer : Bool
  specialtyBagsOrTubingToCenterForPlasmaOrPlatelets : Bool
  deriving Repr, ToJson, FromJson

def CollectionContainers.eligible (x : CollectionContainers) :=
  x.exemptProductUnder33 && (x.containerUsedForCollectionOrStorage ||
    (x.collectedProductSoldWithContainer &&
      ((x.itemOfIntegralInterconnectedCollectionOrPackUnit && x.soldToPlasmapheresisCenterOrBloodBank) ||
        x.specialtyBagsOrTubingToCenterForPlasmaOrPlatelets)))

def CollectionContainers.Criteria (x : CollectionContainers) :=
  x.exemptProductUnder33 ∧ (x.containerUsedForCollectionOrStorage ∨
    (x.itemOfIntegralInterconnectedCollectionOrPackUnit ∧ x.soldToPlasmapheresisCenterOrBloodBank ∧
      x.collectedProductSoldWithContainer) ∨
    (x.specialtyBagsOrTubingToCenterForPlasmaOrPlatelets ∧ x.collectedProductSoldWithContainer))

theorem CollectionContainers.qualified (x : CollectionContainers) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def collectionContainers := relief CollectionContainers.qualified .exemptBoth ⟨true,false,true,true,true,false⟩

structure DialysisGoods where
  hemodialysisProduct : Bool
  suppliedToPatient : Bool
  orderedByLicensedPhysicianAndSurgeon : Bool
  orderUnder4050point7or4227 : Bool
  medicineAsDefinedBy6369 : Bool
  deriving Repr, ToJson, FromJson

def DialysisGoods.eligible (x : DialysisGoods) :=
  x.hemodialysisProduct && x.suppliedToPatient && x.orderedByLicensedPhysicianAndSurgeon &&
   x.orderUnder4050point7or4227 && x.medicineAsDefinedBy6369

def DialysisGoods.Criteria (x : DialysisGoods) :=
  x.medicineAsDefinedBy6369 ∧ x.hemodialysisProduct ∧ x.orderUnder4050point7or4227 ∧
   x.orderedByLicensedPhysicianAndSurgeon ∧ x.suppliedToPatient

theorem DialysisGoods.qualified (x : DialysisGoods) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def dialysisGoods := relief DialysisGoods.qualified .exemptBoth ⟨true,true,true,true,true⟩

inductive MobilityKind where
  | wheelchair | crutch | cane | quadCane | whiteCane | walker | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure MobilityProducts where
  deviceOrReplacementFor : MobilityKind
  soldToIndividualForOwnUse : Bool
  directedByPhysician : Bool
  userLegallyBlind : Bool
  deriving Repr, ToJson, FromJson

def MobilityProducts.eligible (x : MobilityProducts) :=
  x.soldToIndividualForOwnUse && x.directedByPhysician && match x.deviceOrReplacementFor with
   | .whiteCane => x.userLegallyBlind
   | .other => false
   | _ => true

def MobilityProducts.Criteria (x : MobilityProducts) :=
  (x.deviceOrReplacementFor ∈ [MobilityKind.wheelchair,.crutch,.cane,.quadCane,.walker] ∨
    (x.deviceOrReplacementFor = .whiteCane ∧ x.userLegallyBlind)) ∧
     x.directedByPhysician ∧ x.soldToIndividualForOwnUse

theorem MobilityProducts.qualified (x : MobilityProducts) : x.eligible ↔ x.Criteria := by
  cases h : x.deviceOrReplacementFor <;> simp [eligible,Criteria,h] <;> grind

def mobilityProducts := relief MobilityProducts.qualified .exemptBoth ⟨.whiteCane,true,true,false⟩

structure OxygenDelivery where
  systemForDeliveryOfMedicalOxygen : Bool
  soldLeasedOrRentedToIndividual : Bool
  ownUseAsDirectedByPhysician : Bool
  deriving Repr, ToJson, FromJson

def OxygenDelivery.eligible (x : OxygenDelivery) :=
  x.systemForDeliveryOfMedicalOxygen && x.soldLeasedOrRentedToIndividual &&
     x.ownUseAsDirectedByPhysician

def OxygenDelivery.Criteria (x : OxygenDelivery) :=
  x.soldLeasedOrRentedToIndividual ∧ x.ownUseAsDirectedByPhysician ∧
     x.systemForDeliveryOfMedicalOxygen

theorem OxygenDelivery.qualified (x : OxygenDelivery) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def oxygenDelivery := relief OxygenDelivery.qualified .exemptBoth ⟨true,true,true⟩

structure PatientCard where
  medicinalProductUnderBusinessProfessionsDivision10 : Bool
  patientCardholder11362point7 : Bool
  primaryCaregiver11362point7 : Bool
  showedSellerOwn11362point71Card : Bool
  showedSellerOwnValidGovernmentID : Bool
  deriving Repr, ToJson, FromJson

def PatientCard.eligible (x : PatientCard) :=
  x.medicinalProductUnderBusinessProfessionsDivision10 && x.showedSellerOwn11362point71Card &&
    x.showedSellerOwnValidGovernmentID && (x.patientCardholder11362point7 || x.primaryCaregiver11362point7)

def PatientCard.Criteria (x : PatientCard) :=
  (x.primaryCaregiver11362point7 ∨ x.patientCardholder11362point7) ∧
   x.medicinalProductUnderBusinessProfessionsDivision10 ∧ x.showedSellerOwnValidGovernmentID ∧
   x.showedSellerOwn11362point71Card

theorem PatientCard.qualified (x : PatientCard) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def patientCard := relief PatientCard.qualified .exemptBoth ⟨true,true,false,true,false⟩

structure MedicalTags where
  furnishedByOrganizationExempt23701 : Bool
  wornTagAlertingOthersToWearersDisability : Bool
  wornTagAlertingOthersToWearersTreatmentAllergy : Bool
  otherMedicalIdentificationTag : Bool
  deriving Repr, ToJson, FromJson

def MedicalTags.eligible (x : MedicalTags) :=
  x.furnishedByOrganizationExempt23701 && (x.wornTagAlertingOthersToWearersDisability ||
   x.wornTagAlertingOthersToWearersTreatmentAllergy || x.otherMedicalIdentificationTag)

def MedicalTags.Criteria (x : MedicalTags) :=
  (x.wornTagAlertingOthersToWearersDisability ∨ x.wornTagAlertingOthersToWearersTreatmentAllergy ∨
    x.otherMedicalIdentificationTag) ∧ x.furnishedByOrganizationExempt23701

theorem MedicalTags.qualified (x : MedicalTags) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def medicalTags := relief MedicalTags.qualified .exemptBoth ⟨true,false,true,false⟩

theorem personal_card_required :
    ¬PatientCard.eligible ⟨true,true,false,false,true⟩ ∧
    PatientCard.eligible ⟨true,false,true,true,true⟩ := by decide +kernel

end TaxLaw.CheckCorporate
