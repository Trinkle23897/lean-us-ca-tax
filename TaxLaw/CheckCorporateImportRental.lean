import TaxLaw.CheckCorporateRelief
import TaxLaw.UnitedStatesPurchases

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

structure ImproveOutsideRealty where
  holdsPermit6067 : Bool
  purchaserUsedOutOfStateInRealtyContract : Bool
  incorporatedIntoOutOfStateRealtyByThatContractUse : Bool
  gaveSellerWrittenCertificationInBoardForm : Bool
  deriving Repr, ToJson, FromJson

def ImproveOutsideRealty.eligible (x : ImproveOutsideRealty) :=
  x.holdsPermit6067 && x.incorporatedIntoOutOfStateRealtyByThatContractUse &&
  x.purchaserUsedOutOfStateInRealtyContract && x.gaveSellerWrittenCertificationInBoardForm

def ImproveOutsideRealty.Criteria (x : ImproveOutsideRealty) :=
  x.gaveSellerWrittenCertificationInBoardForm ∧ x.holdsPermit6067 ∧
  x.purchaserUsedOutOfStateInRealtyContract ∧ x.incorporatedIntoOutOfStateRealtyByThatContractUse

theorem ImproveOutsideRealty.qualified (x : ImproveOutsideRealty) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def improveOutsideRealty := relief ImproveOutsideRealty.qualified .exemptSale ⟨true,true,true,true⟩

structure ExportPreparation where
  purchasedSolelyForOutsideUse : Bool
  deliveredToBusinessPreparingOrArrangingExports : Bool
  reachedPortOutsideContinentalUS : Bool
  usedBeforePortDelivery : Bool
  deriving Repr, ToJson, FromJson

def ExportPreparation.eligible (x : ExportPreparation) :=
  x.purchasedSolelyForOutsideUse && x.deliveredToBusinessPreparingOrArrangingExports &&
  x.reachedPortOutsideContinentalUS && !x.usedBeforePortDelivery

def ExportPreparation.Criteria (x : ExportPreparation) :=
  x.purchasedSolelyForOutsideUse ∧ ¬x.usedBeforePortDelivery ∧
  x.deliveredToBusinessPreparingOrArrangingExports ∧ x.reachedPortOutsideContinentalUS

theorem ExportPreparation.qualified (x : ExportPreparation) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def exportPreparation := relief ExportPreparation.qualified .exemptSale ⟨true,true,true,false⟩

structure RentalSitus where
  rentInUseTaxMeasure : Bool
  leasedGoodsOutsideCalifornia : Bool
  deriving Repr, ToJson, FromJson

def RentalSitus.eligible (x : RentalSitus) :=
  x.leasedGoodsOutsideCalifornia || x.rentInUseTaxMeasure

def RentalSitus.Criteria (x : RentalSitus) :=
  x.rentInUseTaxMeasure ∨ x.leasedGoodsOutsideCalifornia

theorem RentalSitus.qualified (x : RentalSitus) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def rentalSitus := relief RentalSitus.qualified .exemptSale ⟨false,true⟩

structure InterstateDelivery where
  contractRequiresShipmentOutsideCA : Bool
  actuallyShippedOutsideCA : Bool
  byRetailersFacilities : Bool
  retailerTenderedForOutsideShipment : Bool
  intermediaryTransportsOthersGoodsForPay : Bool
  customsBroker : Bool
  intermediaryPreparesOrArrangesShipment : Bool
  deriving Repr, ToJson, FromJson

def InterstateDelivery.eligible (x : InterstateDelivery) :=
  x.contractRequiresShipmentOutsideCA && x.actuallyShippedOutsideCA &&
  (x.byRetailersFacilities || (x.retailerTenderedForOutsideShipment &&
    (x.intermediaryTransportsOthersGoodsForPay || x.customsBroker || x.intermediaryPreparesOrArrangesShipment)))

def InterstateDelivery.Criteria (x : InterstateDelivery) :=
  (x.byRetailersFacilities ∨ ((x.customsBroker ∨ x.intermediaryPreparesOrArrangesShipment ∨
    x.intermediaryTransportsOthersGoodsForPay) ∧ x.retailerTenderedForOutsideShipment)) ∧
  x.contractRequiresShipmentOutsideCA ∧ x.actuallyShippedOutsideCA

theorem InterstateDelivery.qualified (x : InterstateDelivery) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def interstateDelivery := relief InterstateDelivery.qualified .exemptSale ⟨true,true,false,true,true,false,false⟩

structure UnincorporatedFederalSeller where
  purchasedFromUnincorporatedUSAgencyOrInstrumentality : Bool
  owningAgencyReportedSurplusToBoardOrSuccessor : Bool
  inContractorInventory : Bool
  deriving Repr, ToJson, FromJson

def UnincorporatedFederalSeller.eligible (x : UnincorporatedFederalSeller) :=
  x.purchasedFromUnincorporatedUSAgencyOrInstrumentality &&
  !x.owningAgencyReportedSurplusToBoardOrSuccessor && !x.inContractorInventory

def UnincorporatedFederalSeller.Criteria (x : UnincorporatedFederalSeller) :=
  x.purchasedFromUnincorporatedUSAgencyOrInstrumentality ∧
  ¬(x.inContractorInventory ∨ x.owningAgencyReportedSurplusToBoardOrSuccessor)

theorem UnincorporatedFederalSeller.qualified (x : UnincorporatedFederalSeller) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def unincorporatedFederalSeller := relief UnincorporatedFederalSeller.qualified .exemptUse ⟨true,false,true⟩

structure CharityHealthLiterature where
  medicalHealthLiterature : Bool
  formedAndOperatedForCharity : Bool
  qualifying214 : Bool
  distributesMedicalHealthInformation : Bool
  purchasedFromSameNationalOfficeOrAnotherBranch : Bool
  deriving Repr, ToJson, FromJson

def CharityHealthLiterature.eligible (x : CharityHealthLiterature) :=
  x.medicalHealthLiterature && x.formedAndOperatedForCharity && x.qualifying214 &&
  x.distributesMedicalHealthInformation && x.purchasedFromSameNationalOfficeOrAnotherBranch

def CharityHealthLiterature.Criteria (x : CharityHealthLiterature) :=
  x.formedAndOperatedForCharity ∧ x.qualifying214 ∧ x.distributesMedicalHealthInformation ∧
  x.medicalHealthLiterature ∧ x.purchasedFromSameNationalOfficeOrAnotherBranch

theorem CharityHealthLiterature.qualified (x : CharityHealthLiterature) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def charityHealthLiterature := relief CharityHealthLiterature.qualified .exemptUse ⟨true,true,true,true,true⟩

structure FirstAidMaterials where
  healthSafetyEducationMaterialOrInsignia : Bool
  routinelySoldWithHealthSafetyAndFirstAidClasses : Bool
  nationalCharityFormedAndOperated : Bool
  qualifying214 : Bool
  disseminatesHealthAndSafety : Bool
  purchasedWithinSameNationalOfficeBranchesOrChapters : Bool
  soldByNationalOrganization : Bool
  deriving Repr, ToJson, FromJson

def FirstAidMaterials.eligible (x : FirstAidMaterials) :=
  x.nationalCharityFormedAndOperated && x.qualifying214 && x.disseminatesHealthAndSafety &&
  x.healthSafetyEducationMaterialOrInsignia && x.routinelySoldWithHealthSafetyAndFirstAidClasses &&
  (x.soldByNationalOrganization || x.purchasedWithinSameNationalOfficeBranchesOrChapters)

def FirstAidMaterials.Criteria (x : FirstAidMaterials) :=
  (x.purchasedWithinSameNationalOfficeBranchesOrChapters ∨ x.soldByNationalOrganization) ∧
  x.healthSafetyEducationMaterialOrInsignia ∧ x.routinelySoldWithHealthSafetyAndFirstAidClasses ∧
  x.qualifying214 ∧ x.nationalCharityFormedAndOperated ∧ x.disseminatesHealthAndSafety

theorem FirstAidMaterials.qualified (x : FirstAidMaterials) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def firstAidMaterials := relief FirstAidMaterials.qualified .exemptUse ⟨true,true,true,true,true,true,false⟩

structure TrailerTrip where
  trailerOrSemitrailer : Bool
  movedOrOperatedLaden : Bool
  oneTripPermit4003_5 : Bool
  compliedWithPermit : Bool
  deriving Repr, ToJson, FromJson

def TrailerTrip.eligible (x : TrailerTrip) :=
  x.trailerOrSemitrailer && x.movedOrOperatedLaden && x.oneTripPermit4003_5 && x.compliedWithPermit

def TrailerTrip.Criteria (x : TrailerTrip) :=
  x.oneTripPermit4003_5 ∧ x.compliedWithPermit ∧ x.trailerOrSemitrailer ∧ x.movedOrOperatedLaden

theorem TrailerTrip.qualified (x : TrailerTrip) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def trailerTrip := relief TrailerTrip.qualified .exemptUse ⟨true,true,true,true⟩

structure RailroadWork where
  locomotiveRailCarOrMaintenanceOfWay : Bool
  otherFlangedEquipment : Bool
  interstateOrForeignCommonCarrier : Bool
  ownedOrUsedByCarrier : Bool
  heldToLeaseToCarrier : Bool
  repairCleaningAlterationImprovementOutsideCA : Bool
  becameComponentInWork : Bool
  chargeForRelatedLaborOrService : Bool
  deriving Repr, ToJson, FromJson

def RailroadWork.eligible (x : RailroadWork) :=
  (x.locomotiveRailCarOrMaintenanceOfWay || x.otherFlangedEquipment) &&
  x.interstateOrForeignCommonCarrier && (x.ownedOrUsedByCarrier || x.heldToLeaseToCarrier) &&
  x.repairCleaningAlterationImprovementOutsideCA &&
  (x.becameComponentInWork || x.chargeForRelatedLaborOrService)

def RailroadWork.Criteria (x : RailroadWork) :=
  x.repairCleaningAlterationImprovementOutsideCA ∧ (x.chargeForRelatedLaborOrService ∨ x.becameComponentInWork) ∧
  (x.locomotiveRailCarOrMaintenanceOfWay ∨ x.otherFlangedEquipment) ∧
  (x.ownedOrUsedByCarrier ∨ x.heldToLeaseToCarrier) ∧ x.interstateOrForeignCommonCarrier

theorem RailroadWork.qualified (x : RailroadWork) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def railroadWork := relief RailroadWork.qualified .exemptUse ⟨true,false,true,false,true,true,false,true⟩

def federalPurchases := established "美国政府购入" SaleExemptionsLaw.us_tax_priority
  (SaleExemptionsLaw.publicContract false)

def federalBuildings := established "联邦承包工程" SaleExemptionsLaw.us_tax_priority
  (SaleExemptionsLaw.publicContract true)

structure LeaseInterval where
  amountFixedOn : California.Date
  lessorBoundForInterval : Bool
  lessorMayCancelUnconditionallyOnNotice : Bool
  lesseeBoundForInterval : Bool
  lesseeMayCancelUnconditionallyOnNotice : Bool
  lessorElectedRentalTax6094or6244 : Bool
  deriving Repr, ToJson, FromJson

def leaseBound (sales : Bool) (x : LeaseInterval) :=
  x.amountFixedOn.valid && x.amountFixedOn.stamp < 19650801 &&
  if sales then x.lessorBoundForInterval && !x.lessorMayCancelUnconditionallyOnNotice && !x.lessorElectedRentalTax6094or6244
  else x.lesseeBoundForInterval && !x.lesseeMayCancelUnconditionallyOnNotice

def PriorLease (sales : Bool) (x : LeaseInterval) :=
  x.amountFixedOn.valid ∧ x.amountFixedOn.stamp < 19650801 ∧
  ((sales ∧ x.lessorBoundForInterval ∧ ¬x.lessorMayCancelUnconditionallyOnNotice ∧ ¬x.lessorElectedRentalTax6094or6244) ∨
   (¬sales ∧ x.lesseeBoundForInterval ∧ ¬x.lesseeMayCancelUnconditionallyOnNotice))

theorem binding_lease (s : Bool) (x : LeaseInterval) :
    leaseBound s x ↔ PriorLease s x := by
  cases s <;> simp [leaseBound,PriorLease] <;> grind

def fixed1965 : LeaseInterval := ⟨⟨1965,7,31⟩,true,false,true,false,true⟩
def oldLessor := relief (binding_lease true) .exemptSale fixed1965
def oldLessee := relief (binding_lease false) .exemptUse fixed1965

theorem rental_election_only_defeats_lessor :
    leaseBound true fixed1965 = false ∧ leaseBound false fixed1965 = true ∧
    leaseBound false { fixed1965 with amountFixedOn := ⟨1965,8,1⟩ } = false := by
  decide +kernel

end TaxLaw.CheckCorporate
