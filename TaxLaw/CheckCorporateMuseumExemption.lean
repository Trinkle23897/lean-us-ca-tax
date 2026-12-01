import TaxLaw.CheckCorporateRelief

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

/-- For gifts these facts refer to normal hours, the entire display for the
  six-hour test, and the entire display for educational group visits per Reg. 1669(e). -/
structure Admission where
  significantFreeSpace : Bool
  minimumFreeMinutesPerOpenMonth : Nat
  freeAccessForStudentOrAdultGroup : Bool
  deriving Repr, ToJson, FromJson

def Admission.openFree (v : Admission) :=
  v.significantFreeSpace || v.minimumFreeMinutesPerOpenMonth >= 360 ||
  v.freeAccessForStudentOrAdultGroup

def Admission.Access (v : Admission) :=
  v.freeAccessForStudentOrAdultGroup ∨ v.significantFreeSpace ∨
  6 * 60 ≤ v.minimumFreeMinutesPerOpenMonth

theorem Admission.admits (v : Admission) : v.openFree ↔ v.Access := by
  simp [openFree,Access]
  grind

structure ScienceExhibit where
  admission : Admission
  nonprofitMuseum : Bool
  regularlyOpen : Bool
  operatedByOrForLocalOrStateGovernment : Bool
  operatedBy23701dOrganization : Bool
  sanDiegoAirSpaceOrCaliforniaScience : Bool
  purchasedForAndUsedOnlyForDisplayInside : Bool
  museumValue : Bool
  operatingSuppliesOrEquipment : Bool
  sprungInstantTemporaryExhibitHousing : Bool
  deriving Repr, ToJson, FromJson

def ScienceExhibit.eligible (x : ScienceExhibit) :=
  x.nonprofitMuseum && x.regularlyOpen && x.admission.openFree &&
  (x.operatedByOrForLocalOrStateGovernment || x.operatedBy23701dOrganization) &&
  x.sanDiegoAirSpaceOrCaliforniaScience && x.purchasedForAndUsedOnlyForDisplayInside &&
  (x.sprungInstantTemporaryExhibitHousing || (x.museumValue && !x.operatingSuppliesOrEquipment))

def ScienceExhibit.Criteria (x : ScienceExhibit) :=
  x.sanDiegoAirSpaceOrCaliforniaScience ∧ x.nonprofitMuseum ∧
  (x.operatedByOrForLocalOrStateGovernment ∨ x.operatedBy23701dOrganization) ∧
  ((x.museumValue ∧ ¬x.operatingSuppliesOrEquipment) ∨ x.sprungInstantTemporaryExhibitHousing) ∧
  x.purchasedForAndUsedOnlyForDisplayInside ∧ x.regularlyOpen ∧ x.admission.Access

theorem ScienceExhibit.qualified (x : ScienceExhibit) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria,Admission.admits]
  grind

def scienceExhibit := relief ScienceExhibit.qualified .exemptBoth ⟨⟨false,360,false⟩,true,true,false,true,true,true,false,true,true⟩

structure InventoryGift where
  donatingSeller : Bool
  recipient170b1A : Bool
  locatedInCalifornia : Bool
  acquiredToResellOrIncorporateForResale : Bool
  withdrawnToDonate : Bool
  useBeyondHoldingDisplayingDemonstratingForSale : Bool
  museumRecipient : Bool
  nonprofitMuseum : Bool
  exclusivelyDisplayedToPublicInside : Bool
  admissions : Admission
  deriving Repr, ToJson, FromJson

def InventoryGift.eligible (x : InventoryGift) :=
  x.donatingSeller && x.recipient170b1A && x.locatedInCalifornia &&
  x.acquiredToResellOrIncorporateForResale && x.withdrawnToDonate &&
  !x.useBeyondHoldingDisplayingDemonstratingForSale &&
  (!x.museumRecipient || (x.admissions.openFree && x.nonprofitMuseum && x.exclusivelyDisplayedToPublicInside))

def InventoryGift.Criteria (x : InventoryGift) :=
  x.acquiredToResellOrIncorporateForResale ∧ x.withdrawnToDonate ∧ x.donatingSeller ∧
  ¬x.useBeyondHoldingDisplayingDemonstratingForSale ∧ x.recipient170b1A ∧ x.locatedInCalifornia ∧
  (x.museumRecipient → x.nonprofitMuseum ∧ x.exclusivelyDisplayedToPublicInside ∧ x.admissions.Access)

theorem InventoryGift.qualified (x : InventoryGift) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria,Admission.admits]
  grind

def inventoryGift := relief InventoryGift.qualified .exemptUse ⟨true,true,true,true,true,false,true,true,true,⟨false,360,false⟩⟩

theorem donation_of_inventory (m : InventoryGift) (otherwise : m.eligible = true) :
    ({ m with acquiredToResellOrIncorporateForResale := false } : InventoryGift).eligible = false ∧
    m.recipient170b1A = true := by
  have eligible := (m.qualified).mp otherwise
  simp [InventoryGift.eligible, InventoryGift.Criteria] at *
  grind

theorem admission_minutes :
    Admission.openFree ⟨false,359,false⟩ = false ∧
    Admission.openFree ⟨false,360,false⟩ = true := by decide +kernel

end TaxLaw.CheckCorporate
