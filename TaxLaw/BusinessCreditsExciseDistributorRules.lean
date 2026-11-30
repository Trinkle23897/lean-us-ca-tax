import TaxLaw.BusinessCreditsExciseDistributorTexts
import TaxLaw.CivicAndReligiousExemptions
import TaxLaw.DisasterAndAnnualRoll
import TaxLaw.GovernmentAndCampusProperty
import TaxLaw.ManufacturerDirectoryDecisions
import TaxLaw.NicotineRetailSettlement
import TaxLaw.PossessionAndAirportRent
import TaxLaw.TobaccoPublicAccounts
namespace TaxLaw.BusinessCreditsExciseDistributorLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | exciseDistributor (facts : ExciseDistributorQuestion)
  | vaporRetail (facts : VaporRetailQuestion)
  | smokeAllocations (facts : SmokeAllocationsQuestion)
  | stampLicensing (facts : StampLicensingQuestion)
  | listedTobaccoBrands (facts : ListedTobaccoBrandsQuestion)
  | assessedAsset (facts : AssessedAssetQuestion)
  | publicPropertyTenure (facts : PublicPropertyTenureQuestion)
  | ownerTaxRelief (facts : OwnerTaxReliefQuestion)
  | damagedAssessment (facts : DamagedAssessmentQuestion)
  | agencyAssessment (facts : AgencyAssessmentQuestion)
  | civicPropertyRights (facts : CivicPropertyRightsQuestion)
  | exciseDistributorCalc (facts : DistributorStatement)
  | vaporRetailCalc (facts : VaporRetailSale)
  | smokeAllocationsCalc (facts : ExciseTreasuryData)
  | stampLicensingCalc (facts : ExciseLicenseReview)
  | listedTobaccoBrandsCalc (facts : DirectoryProceeding)
  | assessedAssetCalc (facts : AssessedPropertyRecord)
  | publicPropertyTenureCalc (facts : PossessionRecord)
  | ownerTaxReliefCalc (facts : HomeExemptionFacts)
  | damagedAssessmentCalc (facts : AssessmentReliefEvent)
  | agencyAssessmentCalc (facts : PublicAndCollegeUse)
  | civicPropertyRightsCalc (facts : CharityUseFacts)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | exciseDistributor (v : Judgments TradeEffect)
  | vaporRetail (v : Judgments TradeEffect)
  | smokeAllocations (v : Judgments TradeEffect)
  | stampLicensing (v : Judgments TradeEffect)
  | listedTobaccoBrands (v : Judgments TradeEffect)
  | assessedAsset (v : Judgments TradeEffect)
  | publicPropertyTenure (v : Judgments TradeEffect)
  | ownerTaxRelief (v : Judgments TradeEffect)
  | damagedAssessment (v : Judgments TradeEffect)
  | agencyAssessment (v : Judgments TradeEffect)
  | civicPropertyRights (v : Judgments TradeEffect)
  | exciseDistributorCalc (v : TobaccoTransactionTax)
  | vaporRetailCalc (v : VaporRetailTax)
  | smokeAllocationsCalc (v : ExciseAllocations)
  | stampLicensingCalc (v : DistributorDecisions)
  | listedTobaccoBrandsCalc (v : ListingConsequences)
  | assessedAssetCalc (v : ValuationAndDefault)
  | publicPropertyTenureCalc (v : LeaseAndAssessment)
  | ownerTaxReliefCalc (v : OwnerTaxResult)
  | damagedAssessmentCalc (v : DamageRollOutcome)
  | agencyAssessmentCalc (v : InstitutionalAssessment)
  | civicPropertyRightsCalc (v : OrganizationConditions)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .exciseDistributor x => ByText.fromRule .exciseDistributor
      (ReturnsAndCollectionLaw.resolve (exciseDistributorRule c.label) x) _ (exciseDistributor_cases c.label x)
  | .vaporRetail x => ByText.fromRule .vaporRetail
      (ReturnsAndCollectionLaw.resolve (vaporRetailRule c.label) x) _ (vaporRetail_cases c.label x)
  | .smokeAllocations x => ByText.fromRule .smokeAllocations
      (ReturnsAndCollectionLaw.resolve (smokeAllocationsRule c.label) x) _ (smokeAllocations_cases c.label x)
  | .stampLicensing x => ByText.fromRule .stampLicensing
      (ReturnsAndCollectionLaw.resolve (stampLicensingRule c.label) x) _ (stampLicensing_cases c.label x)
  | .listedTobaccoBrands x => ByText.fromRule .listedTobaccoBrands
      (ReturnsAndCollectionLaw.resolve (listedTobaccoBrandsRule c.label) x) _ (listedTobaccoBrands_cases c.label x)
  | .assessedAsset x => ByText.fromRule .assessedAsset
      (ReturnsAndCollectionLaw.resolve (assessedAssetRule c.label) x) _ (assessedAsset_cases c.label x)
  | .publicPropertyTenure x => ByText.fromRule .publicPropertyTenure
      (ReturnsAndCollectionLaw.resolve (publicPropertyTenureRule c.label) x) _ (publicPropertyTenure_cases c.label x)
  | .ownerTaxRelief x => ByText.fromRule .ownerTaxRelief
      (ReturnsAndCollectionLaw.resolve (ownerTaxReliefRule c.label) x) _ (ownerTaxRelief_cases c.label x)
  | .damagedAssessment x => ByText.fromRule .damagedAssessment
      (ReturnsAndCollectionLaw.resolve (damagedAssessmentRule c.label) x) _ (damagedAssessment_cases c.label x)
  | .agencyAssessment x => ByText.fromRule .agencyAssessment
      (ReturnsAndCollectionLaw.resolve (agencyAssessmentRule c.label) x) _ (agencyAssessment_cases c.label x)
  | .civicPropertyRights x => ByText.fromRule .civicPropertyRights
      (ReturnsAndCollectionLaw.resolve (civicPropertyRightsRule c.label) x) _ (civicPropertyRights_cases c.label x)
  | .exciseDistributorCalc x => ByText.fromRule .exciseDistributorCalc
      (ReturnsAndCollectionLaw.resolve (exciseDistributorCalcRule c.label) x) _ (exciseDistributorCalc_exact c.label x)
  | .vaporRetailCalc x => ByText.fromRule .vaporRetailCalc
      (ReturnsAndCollectionLaw.resolve (vaporRetailCalcRule c.label) x) _ (vaporRetailCalc_exact c.label x)
  | .smokeAllocationsCalc x => ByText.fromRule .smokeAllocationsCalc
      (ReturnsAndCollectionLaw.resolve (smokeAllocationsCalcRule c.label) x) _ (smokeAllocationsCalc_exact c.label x)
  | .stampLicensingCalc x => ByText.fromRule .stampLicensingCalc
      (ReturnsAndCollectionLaw.resolve (stampLicensingCalcRule c.label) x) _ (stampLicensingCalc_exact c.label x)
  | .listedTobaccoBrandsCalc x => ByText.fromRule .listedTobaccoBrandsCalc
      (ReturnsAndCollectionLaw.resolve (listedTobaccoBrandsCalcRule c.label) x) _ (listedTobaccoBrandsCalc_exact c.label x)
  | .assessedAssetCalc x => ByText.fromRule .assessedAssetCalc
      (ReturnsAndCollectionLaw.resolve (assessedAssetCalcRule c.label) x) _ (assessedAssetCalc_exact c.label x)
  | .publicPropertyTenureCalc x => ByText.fromRule .publicPropertyTenureCalc
      (ReturnsAndCollectionLaw.resolve (publicPropertyTenureCalcRule c.label) x) _ (publicPropertyTenureCalc_exact c.label x)
  | .ownerTaxReliefCalc x => ByText.fromRule .ownerTaxReliefCalc
      (ReturnsAndCollectionLaw.resolve (ownerTaxReliefCalcRule c.label) x) _ (ownerTaxReliefCalc_exact c.label x)
  | .damagedAssessmentCalc x => ByText.fromRule .damagedAssessmentCalc
      (ReturnsAndCollectionLaw.resolve (damagedAssessmentCalcRule c.label) x) _ (damagedAssessmentCalc_exact c.label x)
  | .agencyAssessmentCalc x => ByText.fromRule .agencyAssessmentCalc
      (ReturnsAndCollectionLaw.resolve (agencyAssessmentCalcRule c.label) x) _ (agencyAssessmentCalc_exact c.label x)
  | .civicPropertyRightsCalc x => ByText.fromRule .civicPropertyRightsCalc
      (ReturnsAndCollectionLaw.resolve (civicPropertyRightsCalcRule c.label) x) _ (civicPropertyRightsCalc_exact c.label x)

def library : ByText.Group Code Question Reply := ⟨Code.words,findRule⟩
abbrev Given := ByText.Input Code Question
abbrev Enrolled := library.Entry
abbrev program := library.program
abbrev consequence := library.apply
abbrev Disposition := SourceReading.Decision Reply

theorem on_text {p : Paragraphs.Page} (c : Enrolled p) (g : Option Bool) (q : Question) (v : Reply) :
    consequence ⟨c.rule,g,q⟩ = .effect v ↔
      g = some true ∧ p.body.map Prod.snd = c.rule.words ∧ (findRule c.rule q).permits v :=
  ByText.full_reading library c g q v
end TaxLaw.BusinessCreditsExciseDistributorLaw
