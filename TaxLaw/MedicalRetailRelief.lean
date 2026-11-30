import TaxLaw.FoodSalesAndMeals
import TaxLaw.DevicesAndDispensing
import TaxLaw.AdaptiveVehiclesAndFacilityGifts
import TaxLaw.EducationalLoansAndDonations

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
inductive TreatmentItem where
  | device (p : Products.Device)
  | foot (p : FootOrthosis)
  | hearingOrVisionAppliance | otherEquipmentOrAccessory | regulatedAlcohol
  deriving Repr, ToJson, FromJson
def treatmentDevice : TreatmentItem → Products.Device
  | .device (.footSupport _ brace) => .footSupport false brace
  | .device d => d
  | .foot f => .footSupport (customMade f) f.integralToLegBraceOrArtificialLeg
  | .hearingOrVisionAppliance | .otherEquipmentOrAccessory => .other
  | .regulatedAlcohol => .drug true false
structure MedicalSale where
  item : TreatmentItem
  suppliedAs : Products.Furnished
  packagingOrIngredientsOnly : Bool
  deriving Repr, ToJson, FromJson
def medicinalExemption (p : MedicalSale) :=
  let d := treatmentDevice p.item
  if p.packagingOrIngredientsOnly then Products.medicinal d && (p.suppliedAs matches .freeDrugs true true true)
  else Products.given d p.suppliedAs || match p.item with | .foot f => writtenShoe f | _ => false
def medicineSaleRows (src : String) (p : MedicalSale) : Plan RegionalEffect :=
  let d := treatmentDevice p.item
  let k := p.suppliedAs
  let free := (k matches .freeDrugs true true true) && Products.medicinal d
  let forced := !p.packagingOrIngredientsOnly && medicinalExemption p
  let paid := fun b => retailCriterion (forced && b)
  let included := fun b => retailCriterion (Products.medicinal d && b)
  let ordinary := (d matches .drug ..) || d == .insulinOrSyringe
  let bar := fun b => regionalRow (!Products.medicinal d && b) "Excluded device, article or beverage."
  let foot := match p.item with | .foot f => some f | _ => none
  let byOrder := Products.orthoticOrProsthetic d &&
    ((k matches .writtenPhysicianOrPodiatrist) || foot.any (·.writtenOrderFromPhysicianOrPodiatrist))
  let insulin := d == .insulinOrSyringe && (k matches .pharmacistOnDiabetesDirection)
  let special := d == .mammaryOrOstomy
  ⟨src,[retailExempt (medicinalExemption p),paid ((k matches .rx true true true) || byOrder || insulin || special),
    paid (k matches .physicianDentistPodiatristOwnPatient),paid (k matches .facility1250orClinic1200OnOrder),
    paid (k matches .treatmentSaleToEnumeratedProfessionalOrFacility),paid (k matches .stateLocalGovernmentTreatment),
    regionalRow free "Includes packaging and ingredients. Sections 6094 and 6095 charges precluded on them.",
    included ordinary,bar ((d matches .prosthetic ..) || (p.item matches .hearingOrVisionAppliance)),
    bar (!ordinary),bar (d matches .drug _ false),included (!ordinary),
    included (d == .suture),included (d matches .implant ..),
    included ((d matches .orthosis ..) || (d matches .footSupport ..)),
    retailCriterion (foot.any customMade) ++ seek (p.item matches .device (.footSupport true _))
      "Supply individual foot prescription and fabrication evidence using the foot category.",
    included ((d matches .prosthetic ..) || special),included (d == .artificialLimbOrEyeOrPart),
    included (d matches .infusion _),regionalRow true "Health facilities include §1250 facilities and §1200 clinics.",
    paid insulin,paid byOrder,paid special]⟩

def medicalIDRows (src : String) (p : Products.Medical) : Plan RegionalEffect :=
  let a := medicalUse src p
  let defined := if src == "6371" then (p matches .tag _ true) else (p matches .medicinalCannabis _ true _ _)
  ⟨src,[retailExempt (a == some .exemptBoth) ++ seek a.isNone "Match medical sale to section.",
    retailCriterion defined]⟩
def vehicleAdaptRows (src : String) (p : AdaptedCar) : Plan RegionalEffect :=
  let a := modificationBase p
  let ok := a.isSome && benefitAvailable p
  let m := p.adaptation
  let car := ok && !m.partsUsedDirectly && m.completeVehicleSoldToEligibleForPlacard
  ⟨src,[retailExempt (ok && m.partsUsedDirectly) ++ regionalAmount (ok && m.partsUsedDirectly) p.totalCents ++
      seek a.isNone "Reconcile dates and modification costs.",
    regionalRow car "Exempt only the amount attributable to modification." ++ regionalAmount car (a.getD 0),
    retailCriterion (p.sold.valid && m.burn3901 && p.sold.stamp ≥ 20200701 && p.sold.stamp < 20300701)]⟩
def menstrualRows (src : String) (p : PersonalItem) : Plan RegionalEffect :=
  let a := p.article
  let pad := a == .napkin true true
  let product := a == .tampon || pad || a == .sponge || a == .cup
  ⟨src,[retailExempt (hygieneRule false p == some true) ++ startsOn true ⟨2020,1,1⟩,
    retailCriterion product,retailCriterion (a == .tampon),retailCriterion pad,retailCriterion (a == .sponge),retailCriterion (a == .cup)]⟩
inductive BloodArticle where
  | humanBloodPlasmaProductOrDerivativeCollectionOrStorageContainer
  | integratedPackManualOrAutomatedUnit (bloodBankOrCenter componentsSoldWithBagsAndTubing : Bool)
  | bagsOrTubing (centerSellsPlasmaOrPlateletsWithThem : Bool)
  | other
  deriving Repr, ToJson, FromJson
def bloodContainerRows (src : String) (p : BloodArticle × Bool) : Plan RegionalEffect :=
  let special := (p.1 matches .integratedPackManualOrAutomatedUnit true true) || (p.1 matches .bagsOrTubing true)
  let container := special || (p.1 matches .humanBloodPlasmaProductOrDerivativeCollectionOrStorageContainer)
  let bloodExempt33 := p.2
  ⟨src,[retailExempt (bloodExempt33 && container),retailCriterion special]⟩

def patientGiftRows (src : String) (p : PatientDonation) : Plan RegionalEffect :=
  let r := donatedMedicine p
  let period := p.date.valid && p.date.year ≥ 2025 && p.date.year < 2030
  let sale := period && p.medicineAndLicensedRetailer
  let fromLicensee := sale && !p.directDonationFromStock && p.receivedFromAnotherLicenseeForDonation
  let document := fromLicensee && onwardDocument p
  let improper := sale && (p.directDonationFromStock != p.receivedFromAnotherLicenseeForDonation) &&
    p.subsequentNonqualifyingUseByLicensee
  ⟨src,[regionalRow (r.any (·.useExemptAtTransfer)) "Donation exempt from use tax." ++
      seek (sale && p.directDonationFromStock && p.receivedFromAnotherLicenseeForDonation) "Identify the donation route.",
    retailCriterion (patientProgram p && p.directDonationFromStock),
    retailCriterion fromLicensee,regionalRow fromLicensee "Retailer must certify exempt use in writing. Donor keeps certificate at least seven years." ++
      regionalRow (document && p.donorAcceptsInGoodFaith) "Donating licensee relieved of use tax.",
    regionalRow improper "Diverting licensee owes use tax on own cost of similar product. Possible §26031 suspension." ++
      regionalAmount improper p.ownPurchaseCostOfSimilarProduct,
    regionalRow true "Use BPC §26001 medicinal product definitions.",regionalRow true "Use §34010 retailer definition.",
    retailCriterion (qualifyingPatient p),regionalRow true "Repeal." ++ startsOn true ⟨2030,1,1⟩]⟩
def prescribedBrace (castMade : Bool) : MedicalSale := ⟨.foot (shoeExample castMade),.otherwise,false⟩
theorem human_treatment_boundaries :
    medicinalExemption (prescribedBrace false) = false ∧ medicinalExemption (prescribedBrace true) = true ∧
    medicinalExemption ⟨.device (.drug true true),.freeDrugs true true true,true⟩ = true ∧
    medicinalExemption ⟨.device (.drug true true),.freeDrugs true false true,true⟩ = false ∧
    modificationBase (accessibleSale ⟨2030,6,30⟩) = some 320000 ∧
    modificationBase (accessibleSale ⟨2030,7,1⟩) = some 0 ∧
    (donatedMedicine (noChargePatient true)).map (·.donorMinimumYearsToKeepCopy) = some 7 := by decide +kernel
end TaxLaw.StateProcedureLaw
