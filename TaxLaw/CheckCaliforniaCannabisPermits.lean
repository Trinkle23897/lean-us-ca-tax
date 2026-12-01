import TaxLaw.CheckCaliforniaHazardousNotice
import TaxLaw.Home

namespace TaxLaw.CheckCalifornia.Amendment
open Lean StatutoryCheck California


inductive LicenseClass where
  | retailer | nonstorefrontRetailer | microbusiness | nonprofit | authorizedRetail
  | distributor | cultivator | manufacturer | otherRequired | none
  deriving Repr, ToJson, FromJson, DecidableEq

def retailer (l : LicenseClass) : Bool :=
  [LicenseClass.retailer,.nonstorefrontRetailer,.microbusiness,.nonprofit,.authorizedRetail].contains l

def retailLicense (l : LicenseClass) : Prop :=
  l = .authorizedRetail ∨ l = .nonprofit ∨ l = .microbusiness ∨
    l = .retailer ∨ l = .nonstorefrontRetailer

theorem retailer_agrees (l : LicenseClass) : retailer l ↔ retailLicense l := by
  simp [retailer,retailLicense]; grind

structure CannabisTransaction where
  day : Date
  participant : LicenseClass
  cannabisOrProductUnderHSC : Bool
  medicinalCannabisConcentrateOrProduct : Bool
  immaturePlantOrSeed : Bool
  qualityReviewAndTestingPassed26110 : Bool
  titleOrPossessionChangedOrExchanged : Bool
  consideration : Bool
  goodFaith : Bool
  openMarketFairValue : Bool
  informedAndVoluntaryBothSides : Bool
  wholesaleCents : Nat
  applicableHistoricalMarkupCents : Nat
  retailerGrossReceiptsCents : Nat
  deriving Repr, ToJson, FromJson

structure CannabisDefinitions where
  personWithinRetailerDefinition : Bool
  saleOrPurchase : Bool
  entersCommercialMarket : Bool
  armLength : Bool
  historicalAverageMarketPriceCents : Nat
  chapterDefinesCBDIsolateAndSyntheticCannabinoid : Bool
  deriving Repr, ToJson, DecidableEq

def marketEffect (x : CannabisTransaction) : CannabisDefinitions :=
  let sale := x.titleOrPossessionChangedOrExchanged && x.consideration
  let independent := sale && x.goodFaith && x.openMarketFairValue && x.informedAndVoluntaryBothSides
  ⟨retailer x.participant,sale,!x.immaturePlantOrSeed && x.qualityReviewAndTestingPassed26110 &&
    (x.cannabisOrProductUnderHSC || x.medicinalCannabisConcentrateOrProduct),independent,
    if independent then x.wholesaleCents+x.applicableHistoricalMarkupCents else x.retailerGrossReceiptsCents,
    x.day.year == 2026⟩

def marketFacts (x : CannabisTransaction) (a : CannabisDefinitions) : Prop :=
  (a.personWithinRetailerDefinition ↔ retailLicense x.participant) ∧
  (a.saleOrPurchase ↔ x.consideration ∧ x.titleOrPossessionChangedOrExchanged) ∧
  (a.entersCommercialMarket ↔ (x.medicinalCannabisConcentrateOrProduct ∨ x.cannabisOrProductUnderHSC) ∧
    x.qualityReviewAndTestingPassed26110 ∧ ¬x.immaturePlantOrSeed) ∧
  (a.armLength ↔ x.openMarketFairValue ∧ x.informedAndVoluntaryBothSides ∧ a.saleOrPurchase ∧ x.goodFaith) ∧
  ((a.armLength ∧ a.historicalAverageMarketPriceCents = x.applicableHistoricalMarkupCents+x.wholesaleCents) ∨
   (¬a.armLength ∧ a.historicalAverageMarketPriceCents = x.retailerGrossReceiptsCents)) ∧
  (a.chapterDefinesCBDIsolateAndSyntheticCannabinoid ↔ x.day.year = 2026)

def marketRun (x : CannabisTransaction) : Outcome CannabisDefinitions :=
  recordWhen (x.day.year == 2025 || x.day.year == 2026) x.day.valid "Supply the transaction date." (marketEffect x)

def marketLaw (x : CannabisTransaction) : Outcome CannabisDefinitions → Prop :=
  recordLaw (2025 ≤ x.day.year ∧ x.day.year < 2027) x.day.valid "Supply the transaction date." (marketFacts x)

theorem market_agrees (x : CannabisTransaction) (y : Outcome CannabisDefinitions) :
    marketRun x = y ↔ marketLaw x y := by
  apply record_agrees
  · simp; omega
  · rfl
  · rintro ⟨l,s,c,i,p,k⟩
    simp only [marketEffect,marketFacts,CannabisDefinitions.mk.injEq,←retailer_agrees]
    rw [bool_equivalence _ l,bool_equivalence _ s,bool_equivalence _ c,
      bool_equivalence _ i,bool_equivalence _ k]
    simp
    grind

def market : Rule := rule marketLaw marketRun market_agrees
  ⟨⟨2025,4,1⟩,.nonstorefrontRetailer,true,false,false,true,true,true,true,true,false,400,300,620⟩

inductive TaxPermit where
  | current | absent | cancelled | suspended | revoked
  deriving Repr, ToJson, FromJson, DecidableEq

structure LicenseActivity where
  day : Date
  role : LicenseClass
  conductsRetailBusiness : Bool
  permit : TaxPermit
  corporate : Bool
  taxOnProductionOrReceiptCents : Nat
  agencyRequiresSecurity : Bool
  agencyFoundOtherGoodCause : Bool
  unobtainableBecauseProvidersUnavailableOrDeclineIndustry : Bool
  deriving Repr, ToJson, FromJson

structure RetailObligations where
  needsSeparateNoFeeTaxPermit : Bool
  offenseByBusiness : Bool
  offenseByEachCorporateOfficer : Bool
  securityCategoryExpresslyCoversDistributorProductionOrReceipt : Bool
  mayWaiveRequiredSecurityForCause : Bool
  mustConsiderSuretyShortageHardshipWhenFixingSecurity : Bool
  deriving Repr, ToJson, DecidableEq

def retailerEffect (x : LicenseActivity) : RetailObligations :=
  let needed := retailer x.role
  let offense := needed && x.conductsRetailBusiness && x.permit != .current
  let required := x.taxOnProductionOrReceiptCents > 0 && x.agencyRequiresSecurity
  ⟨needed,offense,offense && x.corporate,x.day.year ≥ 2026,
    required && (x.agencyFoundOtherGoodCause || x.unobtainableBecauseProvidersUnavailableOrDeclineIndustry),
    required⟩

def retailRequirements (x : LicenseActivity) (a : RetailObligations) : Prop :=
  (a.needsSeparateNoFeeTaxPermit ↔ retailLicense x.role) ∧
  (a.offenseByBusiness ↔ x.permit ≠ .current ∧ x.conductsRetailBusiness ∧ a.needsSeparateNoFeeTaxPermit) ∧
  (a.offenseByEachCorporateOfficer ↔ x.corporate ∧ a.offenseByBusiness) ∧
  (a.securityCategoryExpresslyCoversDistributorProductionOrReceipt ↔ 2025 < x.day.year) ∧
  (a.mustConsiderSuretyShortageHardshipWhenFixingSecurity ↔
     x.agencyRequiresSecurity ∧ 0 < x.taxOnProductionOrReceiptCents) ∧
  (a.mayWaiveRequiredSecurityForCause ↔ a.mustConsiderSuretyShortageHardshipWhenFixingSecurity ∧
    (x.unobtainableBecauseProvidersUnavailableOrDeclineIndustry ∨ x.agencyFoundOtherGoodCause))

def permitsRun (x : LicenseActivity) : Outcome RetailObligations :=
  recordWhen (x.day.year ≥ 2025 && x.role != .none) x.day.valid "Supply the business date." (retailerEffect x)

def permitsLaw (x : LicenseActivity) : Outcome RetailObligations → Prop :=
  recordLaw (x.role ≠ .none ∧ 2025 ≤ x.day.year) x.day.valid "Supply the business date." (retailRequirements x)

theorem permits_agree (x : LicenseActivity) (y : Outcome RetailObligations) :
    permitsRun x = y ↔ permitsLaw x y := by
  apply record_agrees
  · simp [and_comm]
  · rfl
  · rintro ⟨n,b,c,d,w,s⟩
    simp only [retailerEffect,retailRequirements, RetailObligations.mk.injEq,←retailer_agrees]
    rw [bool_equivalence _ n,bool_equivalence _ b,bool_equivalence _ c,bool_equivalence _ d,
       bool_equivalence _ w,bool_equivalence _ s]
    simp
    grind

def licensedStore : LicenseActivity :=
  ⟨⟨2025,8,24⟩,.retailer,true,.suspended,true,200000,true,false,true⟩

def sellerPermit : Rule := rule permitsLaw permitsRun permits_agree licensedStore

theorem suspended_permit :
    permitsRun licensedStore = .ordinary ⟨true,true,true,false,true,true⟩ ∧
    permitsRun {licensedStore with permit := .current,day := ⟨2026,1,1⟩} =
      .ordinary ⟨true,false,false,true,true,true⟩ := by decide +kernel

structure CannabisAdministration where
  action : Date
  eftFailure : Option Date
  defaulterLicensedForCommercialCannabis : Bool
  remittingTaxImposedOnLicensee : Bool
  departmentRequiresExceptionToFacilitateCollection : Bool
  requiredToHaveBpcLicense : Bool
  overdueTaxCents : Nat
  agencyRequestsCollectionSuit : Bool
  ruleImplementsNewAB8Duty : Bool
  deriving Repr, ToJson, FromJson

structure CannabisAdministrationEffect where
  relieve55050FailurePenalties : Bool
  section55050aInapplicableToCollection : Bool
  taxStillOwedCents : Nat
  minimumAdditionalPenaltyHalfCents : Nat
  subjectToLicenseRevocation : Bool
  cdtfaMaySueAndAttorneyGeneralMustOnRequest : Bool
  attorneyGeneralRequiredToSue : Bool
  emergencyRuleMayLastUntilBeforeReadoption : Option Date
  deriving Repr, ToJson, DecidableEq

def cannabisPowers (x : CannabisAdministration) : CannabisAdministrationEffect :=
  let licensedDebt := if x.requiredToHaveBpcLicense then x.overdueTaxCents else 0
  let emergency := x.ruleImplementsNewAB8Duty && x.action.year ≥ 2026 && x.action.year < 2030
  ⟨x.defaulterLicensedForCommercialCannabis && x.eftFailure.any (fun d => d.year == 2022),
    x.remittingTaxImposedOnLicensee && x.departmentRequiresExceptionToFacilitateCollection,
    x.overdueTaxCents,licensedDebt,licensedDebt > 0,x.overdueTaxCents > 0,
    x.overdueTaxCents > 0 && x.agencyRequestsCollectionSuit,
    if emergency then some (Procedure.months x.action 24) else none⟩

def administrationPowers (x : CannabisAdministration) (a : CannabisAdministrationEffect) : Prop :=
  (a.relieve55050FailurePenalties ↔ x.defaulterLicensedForCommercialCannabis ∧
    ∃ d, x.eftFailure = some d ∧ d.year = 2022) ∧
  (a.section55050aInapplicableToCollection ↔
    x.departmentRequiresExceptionToFacilitateCollection ∧ x.remittingTaxImposedOnLicensee) ∧
  a.taxStillOwedCents = x.overdueTaxCents ∧
  a.minimumAdditionalPenaltyHalfCents = (if x.requiredToHaveBpcLicense then a.taxStillOwedCents else 0) ∧
  (a.subjectToLicenseRevocation ↔ x.requiredToHaveBpcLicense ∧ 0 < a.taxStillOwedCents) ∧
  (a.cdtfaMaySueAndAttorneyGeneralMustOnRequest ↔ 0 < a.taxStillOwedCents) ∧
  (a.attorneyGeneralRequiredToSue ↔ x.agencyRequestsCollectionSuit ∧ 0 < a.taxStillOwedCents) ∧
  a.emergencyRuleMayLastUntilBeforeReadoption =
    if x.action.year ≤ 2029 ∧ 2026 ≤ x.action.year ∧ x.ruleImplementsNewAB8Duty then
      some (Procedure.months x.action 24) else none

def adminRun (x : CannabisAdministration) : Outcome CannabisAdministrationEffect :=
  recordWhen (x.action.year ≥ 2025) (x.action.valid && x.eftFailure.all Date.valid)
    "Supply the date of action and any EFT failure." (cannabisPowers x)

def adminLaw (x : CannabisAdministration) : Outcome CannabisAdministrationEffect → Prop :=
  recordLaw (2025 ≤ x.action.year) (x.eftFailure.all Date.valid ∧ x.action.valid)
    "Supply the date of action and any EFT failure." (administrationPowers x)

theorem admin_agrees (x : CannabisAdministration) (y : Outcome CannabisAdministrationEffect) :
    adminRun x = y ↔ adminLaw x y := by
  apply record_agrees
  · simp
  · simp [and_comm]
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    simp only [cannabisPowers,administrationPowers,CannabisAdministrationEffect.mk.injEq]
    rw [bool_equivalence _ a,bool_equivalence _ b,bool_equivalence _ e,bool_equivalence _ f,
      bool_equivalence _ g]
    cases x.eftFailure <;> cases x.requiredToHaveBpcLicense <;> simp <;> grind (splits := 18)

def cannabisAdministration : Rule := rule adminLaw adminRun admin_agrees
  ⟨⟨2025,3,15⟩,some ⟨2025,2,1⟩,true,true,true,true,35001,true,true⟩

end TaxLaw.CheckCalifornia.Amendment
