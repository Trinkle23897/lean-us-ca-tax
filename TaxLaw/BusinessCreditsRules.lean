import TaxLaw.AlternativeVehicleClaims
import TaxLaw.AppliedBusinessCredits
import TaxLaw.BusinessCreditsTexts
import TaxLaw.ChildAllowanceClaims
import TaxLaw.CollegeBenefitReading
import TaxLaw.CoverageAdvances
import TaxLaw.EarnedIncomeProcedure
import TaxLaw.ElectingBusinesses
import TaxLaw.EmployeeCareProgram
import TaxLaw.EmployerDuties
import TaxLaw.EnergyFactoryAward
import TaxLaw.FuelRefundOnBothReturns
import TaxLaw.HistoricHouseholdCredits
import TaxLaw.HousingAnnualRule
import TaxLaw.IndigenousEmploymentBase
import TaxLaw.MortgageIssueReading
import TaxLaw.PriorEnergyInvestment
import TaxLaw.RailCreditAssignments
import TaxLaw.RemainingIndustrialFuel
import TaxLaw.RenewableProductionLaw
import TaxLaw.ResearchIncentiveReading
import TaxLaw.ResidentEmploymentReading
import TaxLaw.ScholarshipGiftsReading
import TaxLaw.UnusedBusinessDeductions
namespace TaxLaw.BusinessCreditsLaw
open Lean
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | employerPayroll (facts : PayrollCredits)
  | smallPlanCredit (facts : PensionCredits)
  | historicalPayroll (facts : HistoricalJobs)
  | designatedBusinessCosts (facts : SectorExpenses)
  | creditVintage (facts : UnusedBusiness)
  | employerCare (facts : FamilyBusiness)
  | shopOrBuilding (facts : ShopOrBuilding)
  | fuelProduction (facts : DrillingAndRefining)
  | investmentClaims (facts : InvestmentClaims)
  | powerClaims (facts : QualifiedPower)
  | cleanPlant (facts : CleanPlantClaims)
  | partClaim (facts : PartClaim)
  | oxideClaim (facts : OxideQuestion)
  | earnedLimits (facts : GeneralLimitQuestion)
  | fuelLots (facts : TransportCredit)
  | earlierFuels (facts : EarlierFuels)
  | plantAwards (facts : IndustrialApplications)
  | pastHousehold (facts : PriorHousehold)
  | oldIndustry (facts : NonconventionalIssue)
  | priorMotor (facts : AlternativeMotorIssue)
  | oldProduction (facts : EarlierProductionIssue)
  | priorInvestment (facts : PriorInvestmentIssue)
  | bottledCredit (facts : SpiritsCreditIssue)
  | accessFirms (facts : AccessCostIssue)
  | priorPremium (facts : HctcProcedure)
  | creditedAtSource (facts : CollectionCredits)
  | earnedRefunds (facts : EarnedRefundIssue)
  | staffingClaims (facts : OpportunityIssue)
  | propertyClaims (facts : PropertyCreditIssue)
  | annualMonetization (facts : MonetizationIssue)
  | mixedFuels (facts : FuelExciseIssue)
  | refundOfDuty (facts : FuelRecoveryIssue)
  | researchEntries (facts : ResearchOutlays)
  | studyLimits (facts : ResearchIssue)
  | housingLimits (facts : HousingIssue)
  | personalLimits (facts : ChildLimitQuery)
  | placementAwards (facts : PlacementQuery)
  | careSpending (facts : CareExpenseIssue)
  | educationTerms (facts : HigherLearningQuery)
  | educationalGifts (facts : ScholarshipGifts)
  | creditsOnHomes (facts : MortgageQuery)
  | payrollContributions (facts : EmploymentTaxQuestion)
  | employerWages (facts : EmployerObligation)
  | businessCombined (facts : JointBusiness)
  | priorFuelTax (facts : JointBusiness × EarlierFuels)
  | propertyDisposition (facts : PropertySaleReturn)
  | monetizedProject (facts : EnergyFiling)
  | fuelDistributionJoint (facts : FuelFiling)
  | researchJoint (facts : LaboratoryReturn)
  | housingJoint (facts : HousingFiling)
  | dependentsJoint (facts : TaxLaw.Return)
  | placementJoint (facts : PlacementFiling)
  | dependentCareJoint (facts : FacilityReturn)
  | educationJoint (facts : CollegeApplication)
  | ownerBenefitsJoint (facts : HomeCreditsReturn)
  | paydayJoint (facts : WageHousehold)
  | homeEmployerJoint (facts : HouseholdEmployer)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | employerPayroll (v : Judgments CreditEffect)
  | smallPlanCredit (v : Judgments CreditEffect)
  | historicalPayroll (v : Judgments CreditEffect)
  | designatedBusinessCosts (v : Judgments CreditEffect)
  | creditVintage (v : Judgments CarryDecision)
  | employerCare (v : Judgments CreditEffect)
  | shopOrBuilding (v : Judgments CreditEffect)
  | fuelProduction (v : Judgments CreditEffect)
  | investmentClaims (v : Judgments CreditEffect)
  | powerClaims (v : Judgments CreditEffect)
  | cleanPlant (v : Judgments CreditEffect)
  | partClaim (v : Judgments CreditEffect)
  | oxideClaim (v : Judgments CreditEffect)
  | earnedLimits (v : Judgments CreditEffect)
  | fuelLots (v : Judgments CreditEffect)
  | earlierFuels (v : Judgments CreditEffect)
  | plantAwards (v : Judgments CreditEffect)
  | pastHousehold (v : Judgments CreditEffect)
  | oldIndustry (v : Judgments CreditEffect)
  | priorMotor (v : Judgments CreditEffect)
  | oldProduction (v : Judgments CreditEffect)
  | priorInvestment (v : Judgments CreditEffect)
  | bottledCredit (v : Judgments CreditEffect)
  | accessFirms (v : Judgments CreditEffect)
  | priorPremium (v : Judgments CreditEffect)
  | creditedAtSource (v : Judgments CreditEffect)
  | earnedRefunds (v : Judgments CreditEffect)
  | staffingClaims (v : Judgments CreditEffect)
  | propertyClaims (v : Judgments CreditEffect)
  | annualMonetization (v : Judgments CreditEffect)
  | mixedFuels (v : Judgments CreditEffect)
  | refundOfDuty (v : Judgments CreditEffect)
  | researchEntries (v : Judgments CreditEffect)
  | studyLimits (v : Judgments CreditEffect)
  | housingLimits (v : Judgments CreditEffect)
  | personalLimits (v : Judgments CreditEffect)
  | placementAwards (v : Judgments CreditEffect)
  | careSpending (v : Judgments CreditEffect)
  | educationTerms (v : Judgments CreditEffect)
  | educationalGifts (v : Judgments CreditEffect)
  | creditsOnHomes (v : Judgments CreditEffect)
  | payrollContributions (v : Judgments CreditEffect)
  | employerWages (v : Judgments CreditEffect)
  | businessCombined (v : JointCreditResult)
  | priorFuelTax (v : JointCreditResult)
  | propertyDisposition (v : SaleAndCreditBooks)
  | monetizedProject (v : MonetizedTax)
  | fuelDistributionJoint (v : TaxAndFuel)
  | researchJoint (v : ResearchFiling)
  | housingJoint (v : HousingResult)
  | dependentsJoint (v : FamilyClaimAccount)
  | placementJoint (v : AdoptiveAccount)
  | dependentCareJoint (v : FamilyCarePosting)
  | educationJoint (v : LearningAccount)
  | ownerBenefitsJoint (v : HomeownerAccount)
  | paydayJoint (v : WageHouseholdResults)
  | homeEmployerJoint (v : PayrollIncludingHome)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .employerPayroll x => ByText.fromRule .employerPayroll
      (ReturnsAndCollectionLaw.resolve (employerPayrollRule c.label) x) _ (employerPayroll_cases c.label x)
  | .smallPlanCredit x => ByText.fromRule .smallPlanCredit
      (ReturnsAndCollectionLaw.resolve (smallPlanCreditRule c.label) x) _ (smallPlanCredit_cases c.label x)
  | .historicalPayroll x => ByText.fromRule .historicalPayroll
      (ReturnsAndCollectionLaw.resolve (historicalPayrollRule c.label) x) _ (historicalPayroll_cases c.label x)
  | .designatedBusinessCosts x => ByText.fromRule .designatedBusinessCosts
      (ReturnsAndCollectionLaw.resolve (designatedBusinessCostsRule c.label) x) _ (designatedBusinessCosts_cases c.label x)
  | .creditVintage x => ByText.fromRule .creditVintage
      (ReturnsAndCollectionLaw.resolve (creditVintageRule c.label) x) _ (creditVintage_cases c.label x)
  | .employerCare x => ByText.fromRule .employerCare
      (ReturnsAndCollectionLaw.resolve (employerCareRule c.label) x) _ (employerCare_cases c.label x)
  | .shopOrBuilding x => ByText.fromRule .shopOrBuilding
      (ReturnsAndCollectionLaw.resolve (shopOrBuildingRule c.label) x) _ (shopOrBuilding_cases c.label x)
  | .fuelProduction x => ByText.fromRule .fuelProduction
      (ReturnsAndCollectionLaw.resolve (fuelProductionRule c.label) x) _ (fuelProduction_cases c.label x)
  | .investmentClaims x => ByText.fromRule .investmentClaims
      (ReturnsAndCollectionLaw.resolve (investmentClaimsRule c.label) x) _ (investmentClaims_cases c.label x)
  | .powerClaims x => ByText.fromRule .powerClaims
      (ReturnsAndCollectionLaw.resolve (powerClaimsRule c.label) x) _ (powerClaims_cases c.label x)
  | .cleanPlant x => ByText.fromRule .cleanPlant
      (ReturnsAndCollectionLaw.resolve (cleanPlantRule c.label) x) _ (cleanPlant_cases c.label x)
  | .partClaim x => ByText.fromRule .partClaim
      (ReturnsAndCollectionLaw.resolve (partClaimRule c.label) x) _ (partClaim_cases c.label x)
  | .oxideClaim x => ByText.fromRule .oxideClaim
      (ReturnsAndCollectionLaw.resolve (oxideClaimRule c.label) x) _ (oxideClaim_cases c.label x)
  | .earnedLimits x => ByText.fromRule .earnedLimits
      (ReturnsAndCollectionLaw.resolve (earnedLimitsRule c.label) x) _ (earnedLimits_cases c.label x)
  | .fuelLots x => ByText.fromRule .fuelLots
      (ReturnsAndCollectionLaw.resolve (fuelLotsRule c.label) x) _ (fuelLots_cases c.label x)
  | .earlierFuels x => ByText.fromRule .earlierFuels
      (ReturnsAndCollectionLaw.resolve (earlierFuelsRule c.label) x) _ (earlierFuels_cases c.label x)
  | .plantAwards x => ByText.fromRule .plantAwards
      (ReturnsAndCollectionLaw.resolve (plantAwardsRule c.label) x) _ (plantAwards_cases c.label x)
  | .pastHousehold x => ByText.fromRule .pastHousehold
      (ReturnsAndCollectionLaw.resolve (pastHouseholdRule c.label) x) _ (pastHousehold_cases c.label x)
  | .oldIndustry x => ByText.fromRule .oldIndustry
      (ReturnsAndCollectionLaw.resolve (oldIndustryRule c.label) x) _ (oldIndustry_cases c.label x)
  | .priorMotor x => ByText.fromRule .priorMotor
      (ReturnsAndCollectionLaw.resolve (priorMotorRule c.label) x) _ (priorMotor_cases c.label x)
  | .oldProduction x => ByText.fromRule .oldProduction
      (ReturnsAndCollectionLaw.resolve (oldProductionRule c.label) x) _ (oldProduction_cases c.label x)
  | .priorInvestment x => ByText.fromRule .priorInvestment
      (ReturnsAndCollectionLaw.resolve (priorInvestmentRule c.label) x) _ (priorInvestment_cases c.label x)
  | .bottledCredit x => ByText.fromRule .bottledCredit
      (ReturnsAndCollectionLaw.resolve (bottledCreditRule c.label) x) _ (bottledCredit_cases c.label x)
  | .accessFirms x => ByText.fromRule .accessFirms
      (ReturnsAndCollectionLaw.resolve (accessFirmsRule c.label) x) _ (accessFirms_cases c.label x)
  | .priorPremium x => ByText.fromRule .priorPremium
      (ReturnsAndCollectionLaw.resolve (priorPremiumRule c.label) x) _ (priorPremium_cases c.label x)
  | .creditedAtSource x => ByText.fromRule .creditedAtSource
      (ReturnsAndCollectionLaw.resolve (creditedAtSourceRule c.label) x) _ (creditedAtSource_cases c.label x)
  | .earnedRefunds x => ByText.fromRule .earnedRefunds
      (ReturnsAndCollectionLaw.resolve (earnedRefundsRule c.label) x) _ (earnedRefunds_cases c.label x)
  | .staffingClaims x => ByText.fromRule .staffingClaims
      (ReturnsAndCollectionLaw.resolve (staffingClaimsRule c.label) x) _ (staffingClaims_cases c.label x)
  | .propertyClaims x => ByText.fromRule .propertyClaims
      (ReturnsAndCollectionLaw.resolve (propertyClaimsRule c.label) x) _ (propertyClaims_cases c.label x)
  | .annualMonetization x => ByText.fromRule .annualMonetization
      (ReturnsAndCollectionLaw.resolve (annualMonetizationRule c.label) x) _ (annualMonetization_cases c.label x)
  | .mixedFuels x => ByText.fromRule .mixedFuels
      (ReturnsAndCollectionLaw.resolve (mixedFuelsRule c.label) x) _ (mixedFuels_cases c.label x)
  | .refundOfDuty x => ByText.fromRule .refundOfDuty
      (ReturnsAndCollectionLaw.resolve (refundOfDutyRule c.label) x) _ (refundOfDuty_cases c.label x)
  | .researchEntries x => ByText.fromRule .researchEntries
      (ReturnsAndCollectionLaw.resolve (researchEntriesRule c.label) x) _ (researchEntries_cases c.label x)
  | .studyLimits x => ByText.fromRule .studyLimits
      (ReturnsAndCollectionLaw.resolve (studyLimitsRule c.label) x) _ (studyLimits_cases c.label x)
  | .housingLimits x => ByText.fromRule .housingLimits
      (ReturnsAndCollectionLaw.resolve (housingLimitsRule c.label) x) _ (housingLimits_cases c.label x)
  | .personalLimits x => ByText.fromRule .personalLimits
      (ReturnsAndCollectionLaw.resolve (personalLimitsRule c.label) x) _ (personalLimits_cases c.label x)
  | .placementAwards x => ByText.fromRule .placementAwards
      (ReturnsAndCollectionLaw.resolve (placementAwardsRule c.label) x) _ (placementAwards_cases c.label x)
  | .careSpending x => ByText.fromRule .careSpending
      (ReturnsAndCollectionLaw.resolve (careSpendingRule c.label) x) _ (careSpending_cases c.label x)
  | .educationTerms x => ByText.fromRule .educationTerms
      (ReturnsAndCollectionLaw.resolve (educationTermsRule c.label) x) _ (educationTerms_cases c.label x)
  | .educationalGifts x => ByText.fromRule .educationalGifts
      (ReturnsAndCollectionLaw.resolve (educationalGiftsRule c.label) x) _ (educationalGifts_cases c.label x)
  | .creditsOnHomes x => ByText.fromRule .creditsOnHomes
      (ReturnsAndCollectionLaw.resolve (creditsOnHomesRule c.label) x) _ (creditsOnHomes_cases c.label x)
  | .payrollContributions x => ByText.fromRule .payrollContributions
      (ReturnsAndCollectionLaw.resolve (payrollContributionsRule c.label) x) _ (payrollContributions_cases c.label x)
  | .employerWages x => ByText.fromRule .employerWages
      (ReturnsAndCollectionLaw.resolve (employerWagesRule c.label) x) _ (employerWages_cases c.label x)
  | .businessCombined x => ByText.fromRule .businessCombined
      (ReturnsAndCollectionLaw.resolve (businessJointRule c.label) x) _ (businessJoint_exact c.label x)
  | .priorFuelTax x => ByText.fromRule .priorFuelTax
      (ReturnsAndCollectionLaw.resolve (fuelBackRule c.label) x) _ (fuelBack_exact c.label x)
  | .propertyDisposition x => ByText.fromRule .propertyDisposition
      (ReturnsAndCollectionLaw.resolve (propertySaleRule c.label) x) _ (propertySale_exact c.label x)
  | .monetizedProject x => ByText.fromRule .monetizedProject
      (ReturnsAndCollectionLaw.resolve (electionBooksRule c.label) x) _ (electionBooks_exact c.label x)
  | .fuelDistributionJoint x => ByText.fromRule .fuelDistributionJoint
      (ReturnsAndCollectionLaw.resolve (fuelFilingRule c.label) x) _ (fuelFiling_exact c.label x)
  | .researchJoint x => ByText.fromRule .researchJoint
      (ReturnsAndCollectionLaw.resolve (laboratoryRule c.label) x) _ (laboratory_exact c.label x)
  | .housingJoint x => ByText.fromRule .housingJoint
      (ReturnsAndCollectionLaw.resolve (housingFilingRule c.label) x) _ (housingFiling_exact c.label x)
  | .dependentsJoint x => ByText.fromRule .dependentsJoint
      (ReturnsAndCollectionLaw.resolve (filingLimitsRule c.label) x) _ (filingLimits_exact c.label x)
  | .placementJoint x => ByText.fromRule .placementJoint
      (ReturnsAndCollectionLaw.resolve (adoptionFilingRule c.label) x) _ (adoptionFiling_exact c.label x)
  | .dependentCareJoint x => ByText.fromRule .dependentCareJoint
      (ReturnsAndCollectionLaw.resolve (familyCareRule c.label) x) _ (familyCare_exact c.label x)
  | .educationJoint x => ByText.fromRule .educationJoint
      (ReturnsAndCollectionLaw.resolve (educationFilingRule c.label) x) _ (educationFiling_exact c.label x)
  | .ownerBenefitsJoint x => ByText.fromRule .ownerBenefitsJoint
      (ReturnsAndCollectionLaw.resolve (residentialCreditRule c.label) x) _ (residentialCredit_exact c.label x)
  | .paydayJoint x => ByText.fromRule .paydayJoint
      (ReturnsAndCollectionLaw.resolve (payrollHouseholdRule c.label) x) _ (payrollHousehold_exact c.label x)
  | .homeEmployerJoint x => ByText.fromRule .homeEmployerJoint
      (ReturnsAndCollectionLaw.resolve (homeEmployerJointRule c.label) x) _ (homeEmployerJoint_exact c.label x)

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
end TaxLaw.BusinessCreditsLaw
