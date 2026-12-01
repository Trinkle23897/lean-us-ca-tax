import TaxLaw.CheckCorporateRelief

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

structure ShelterAuction where
  soldToWinningBidder : Bool
  auctionConductedByOrAffiliatedWithOrganization : Bool
  organizationExempt23701d : Bool
  purposeToFundShelterForHomelessIndividualsAndFamilies : Bool
  allAuctionRevenueActuallySpentOnThatPurpose : Bool
  maximumEditionsInAnyTwelveMonthsIncludingThisSale : Nat
  deriving Repr, ToJson, FromJson

def ShelterAuction.eligible (x : ShelterAuction) :=
  x.maximumEditionsInAnyTwelveMonthsIncludingThisSale == 1 &&
   x.soldToWinningBidder && x.auctionConductedByOrAffiliatedWithOrganization &&
   x.organizationExempt23701d && x.purposeToFundShelterForHomelessIndividualsAndFamilies &&
   x.allAuctionRevenueActuallySpentOnThatPurpose

def ShelterAuction.Criteria (x : ShelterAuction) :=
  x.soldToWinningBidder ∧ x.purposeToFundShelterForHomelessIndividualsAndFamilies ∧
    x.organizationExempt23701d ∧ x.auctionConductedByOrAffiliatedWithOrganization ∧
    x.allAuctionRevenueActuallySpentOnThatPurpose ∧
    0 < x.maximumEditionsInAnyTwelveMonthsIncludingThisSale ∧
    x.maximumEditionsInAnyTwelveMonthsIncludingThisSale < 2

theorem ShelterAuction.qualified (x : ShelterAuction) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def shelterAuction := relief ShelterAuction.qualified .exemptBoth ⟨true,true,true,true,true,2⟩

structure HospiceStore where
  usedClothingHouseholdOrOtherRetailItem : Bool
  itemSoldByThriftStoreOperatedByThisOrganization : Bool
  organizationExempt23701d : Bool
  providesMedicalHospiceOrSocialServicesToPatients1568point01c : Bool
  storeFundsThoseServicesForChronicallyIll : Bool
  netOperatingIncomeCents : Int
  incomeActuallyAppliedToTheseServicesCents : Nat
  deriving Repr, ToJson, FromJson

def HospiceStore.eligible (x : HospiceStore) :=
  x.usedClothingHouseholdOrOtherRetailItem && x.itemSoldByThriftStoreOperatedByThisOrganization &&
    x.organizationExempt23701d && x.providesMedicalHospiceOrSocialServicesToPatients1568point01c &&
    x.storeFundsThoseServicesForChronicallyIll &&
    4*(x.incomeActuallyAppliedToTheseServicesCents : Int) ≥ 3*x.netOperatingIncomeCents

def HospiceStore.Criteria (x : HospiceStore) :=
  x.itemSoldByThriftStoreOperatedByThisOrganization ∧ x.usedClothingHouseholdOrOtherRetailItem ∧
    x.storeFundsThoseServicesForChronicallyIll ∧ x.organizationExempt23701d ∧
    x.providesMedicalHospiceOrSocialServicesToPatients1568point01c ∧
    75*x.netOperatingIncomeCents ≤ 100*(x.incomeActuallyAppliedToTheseServicesCents : Int)

theorem HospiceStore.qualified (x : HospiceStore) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def hospiceStore := relief HospiceStore.qualified .exemptBoth ⟨true,true,true,true,true,400000,300000⟩

structure WelfareStore where
  itemSoldByThriftStoreOnMilitaryInstallation : Bool
  operatorWelfareSociety10USC1033 : Bool
  inPartnershipWithDepartmentOfDefense : Bool
  financialEducationalAndOtherAssistanceToNeedyMembersEligibleFamiliesAndSurvivors : Bool
  deriving Repr, ToJson, FromJson

def WelfareStore.eligible (x : WelfareStore) :=
  x.itemSoldByThriftStoreOnMilitaryInstallation && x.operatorWelfareSociety10USC1033 &&
    x.inPartnershipWithDepartmentOfDefense &&
    x.financialEducationalAndOtherAssistanceToNeedyMembersEligibleFamiliesAndSurvivors

def WelfareStore.Criteria (x : WelfareStore) :=
  x.operatorWelfareSociety10USC1033 ∧ x.itemSoldByThriftStoreOnMilitaryInstallation ∧
    x.financialEducationalAndOtherAssistanceToNeedyMembersEligibleFamiliesAndSurvivors ∧
    x.inPartnershipWithDepartmentOfDefense

theorem WelfareStore.qualified (x : WelfareStore) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def welfareStore := relief WelfareStore.qualified .exemptBoth ⟨true,true,true,true⟩

structure SchoolFriends where
  nonprofit : Bool
  stateOrPoliticalSubdivision : Bool
  allProfitsFurtherOrganizationPurposes : Bool
  ptaCharteredByCaliforniaCongress : Bool
  equivalentPublicOrPrivateSchoolServices : Bool
  authorizedWithinSchoolBySchool : Bool
  cooperativeParentNurserySchool : Bool
  friendsOrEquivalentServingDistrictMunicipalOrCountyLibraryInState : Bool
  authorizedWithinLibraryByLibrary : Bool
  deriving Repr, ToJson, FromJson

def SchoolFriends.eligible (x : SchoolFriends) :=
  !x.stateOrPoliticalSubdivision && x.nonprofit && x.allProfitsFurtherOrganizationPurposes &&
    (x.cooperativeParentNurserySchool || x.ptaCharteredByCaliforniaCongress ||
     (x.equivalentPublicOrPrivateSchoolServices && x.authorizedWithinSchoolBySchool) ||
     (x.friendsOrEquivalentServingDistrictMunicipalOrCountyLibraryInState && x.authorizedWithinLibraryByLibrary))

def SchoolFriends.Criteria (x : SchoolFriends) :=
  (x.ptaCharteredByCaliforniaCongress ∨
     (x.authorizedWithinSchoolBySchool ∧ x.equivalentPublicOrPrivateSchoolServices) ∨
     x.cooperativeParentNurserySchool ∨
     (x.authorizedWithinLibraryByLibrary ∧ x.friendsOrEquivalentServingDistrictMunicipalOrCountyLibraryInState)) ∧
     x.allProfitsFurtherOrganizationPurposes ∧ x.nonprofit ∧ ¬x.stateOrPoliticalSubdivision

theorem SchoolFriends.qualified (x : SchoolFriends) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def schoolFriends := relief SchoolFriends.qualified .consumer ⟨true,false,true,false,false,false,false,true,true⟩

structure MuseumRummage where
  nonprofitAuxiliaryOfCityOrCountyMuseumInState : Bool
  authorizedWithinMuseumByGoverningAuthority : Bool
  heldAtAnnualRummageSale : Bool
  uninterruptedPriorYearsOfAnnualRummageSales : Nat
  allProfitsFurtherOrganizationPurposes : Bool
  stateOrPoliticalSubdivision : Bool
  deriving Repr, ToJson, FromJson

def MuseumRummage.eligible (x : MuseumRummage) :=
  x.nonprofitAuxiliaryOfCityOrCountyMuseumInState && x.authorizedWithinMuseumByGoverningAuthority &&
    x.heldAtAnnualRummageSale && x.uninterruptedPriorYearsOfAnnualRummageSales ≥ 5 &&
    x.allProfitsFurtherOrganizationPurposes && !x.stateOrPoliticalSubdivision

def MuseumRummage.Criteria (x : MuseumRummage) :=
  x.heldAtAnnualRummageSale ∧ 4 < x.uninterruptedPriorYearsOfAnnualRummageSales ∧
    x.authorizedWithinMuseumByGoverningAuthority ∧ x.nonprofitAuxiliaryOfCityOrCountyMuseumInState ∧
    ¬x.stateOrPoliticalSubdivision ∧ x.allProfitsFurtherOrganizationPurposes

theorem MuseumRummage.qualified (x : MuseumRummage) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def museumRummage := relief MuseumRummage.qualified .consumer ⟨true,true,true,5,true,false⟩

structure PovertySales where
  formedAndOperatedForCharity : Bool
  welfareExemption214 : Bool
  relievesPovertyAndDistress : Bool
  organizationMadePreparedAssembledOrManufacturedGoods : Bool
  salesAndDonationsAssistBuyersAndDonees : Bool
  deriving Repr, ToJson, FromJson

def PovertySales.eligible (x : PovertySales) :=
  x.organizationMadePreparedAssembledOrManufacturedGoods && x.formedAndOperatedForCharity &&
    x.welfareExemption214 && x.relievesPovertyAndDistress && x.salesAndDonationsAssistBuyersAndDonees

def PovertySales.Criteria (x : PovertySales) :=
  x.formedAndOperatedForCharity ∧ x.relievesPovertyAndDistress ∧
    x.salesAndDonationsAssistBuyersAndDonees ∧ x.welfareExemption214 ∧
    x.organizationMadePreparedAssembledOrManufacturedGoods

theorem PovertySales.qualified (x : PovertySales) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def povertySales := relief PovertySales.qualified .exemptBoth ⟨true,true,true,true,true⟩

structure SchoolClothing where
  newChildrensClothing : Bool
  soldToOrganizationForFreeDistributionToElementarySchoolChildren : Bool
  organizedAndOperatedForCharity : Bool
  exempt23701d : Bool
  relievesPovertyAndDistress : Bool
  clothingPrimarilyAssistsThoseInFinancialDistress : Bool
  deriving Repr, ToJson, FromJson

def SchoolClothing.eligible (x : SchoolClothing) :=
  x.newChildrensClothing && x.soldToOrganizationForFreeDistributionToElementarySchoolChildren &&
    x.organizedAndOperatedForCharity && x.exempt23701d && x.relievesPovertyAndDistress &&
    x.clothingPrimarilyAssistsThoseInFinancialDistress

def SchoolClothing.Criteria (x : SchoolClothing) :=
  x.exempt23701d ∧ x.organizedAndOperatedForCharity ∧ x.relievesPovertyAndDistress ∧
    x.clothingPrimarilyAssistsThoseInFinancialDistress ∧ x.newChildrensClothing ∧
    x.soldToOrganizationForFreeDistributionToElementarySchoolChildren

theorem SchoolClothing.qualified (x : SchoolClothing) : x.eligible ↔ x.Criteria := by
  simp [eligible,Criteria]
  grind

def schoolClothing := relief SchoolClothing.qualified .exemptBoth ⟨true,true,true,true,true,true⟩

end TaxLaw.CheckCorporate
