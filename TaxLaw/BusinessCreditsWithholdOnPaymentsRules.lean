import TaxLaw.AnnualFarmElection
import TaxLaw.BusinessCreditsWithholdOnPaymentsTexts
import TaxLaw.BusinessExpenseFilings
import TaxLaw.CorporateForeignRecovery
import TaxLaw.CoveredReceipts
import TaxLaw.DebtMarketFilings
import TaxLaw.EstateOfDebtor
import TaxLaw.FATCAPayments
import TaxLaw.FamilyTransferValue
import TaxLaw.ForwardYearResults
import TaxLaw.LaterGenerations
import TaxLaw.OceanTaxReturn
import TaxLaw.OpportunityInvestors
import TaxLaw.PayrollWithholdingReading
import TaxLaw.PortfolioFundReturns
import TaxLaw.RetirementAndBackup
import TaxLaw.TermIncomeReturns
import TaxLaw.WageDisclosures
namespace TaxLaw.BusinessCreditsWithholdOnPaymentsLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | withholdOnPayments (facts : WithholdingAtSource)
  | acquiredRights (facts : GoodwillQuestion)
  | financedPolicies (facts : InsuranceExpenseQuestion)
  | ordinaryVoucher (facts : ExpenseLimitation)
  | insuredEmployees (facts : GroupTermRules)
  | employerRecords (facts : WorkerRecords)
  | securityClosings (facts : SecurityClosingFacts)
  | futuresRecognition (facts : QualifiedMarketFacts)
  | syntheticResults (facts : SyntheticTransactions)
  | issuePrices (facts : DebtPricingCases)
  | bondDiscount (facts : BondDiscountCases)
  | billIncome (facts : ObligationPeriods)
  | stripPurchases (facts : SeparatedInterest)
  | fundDefinitions (facts : FundDefinition)
  | excessReturns (facts : ExcessTaxReading)
  | qefObligations (facts : ElectingFundRead)
  | foreignMark (facts : ForeignMarkQuestion)
  | farmAndFish (facts : FarmingElection)
  | errorYears (facts : ErrorYearQuestion)
  | recoveredProperty (facts : ExpropriationQuestion)
  | vesselElections (facts : MerchantQualification)
  | freightReturns (facts : TransportationQuestion)
  | bankruptEntities (facts : BankruptReading)
  | opportunityZones (facts : ZoneAssets)
  | fatcaIncome (facts : ForeignPayeeRead)
  | beneficiaryInterests (facts : GenerationalQuestions)
  | skipTax (facts : SkipTaxQuestions)
  | skipExemption (facts : ExemptionQuestions)
  | coveredReceipts (facts : AnnualExpatriateQuestions)
  | familyAssets (facts : FamilyAssetQuestions)
  | nonWageTax (facts : PayeeQuestions)
  | paydayJoint (facts : WageHousehold)
  | ordinaryCostsJoint (facts : OrdinaryExpenseFiling)
  | lifeEmployerJoint (facts : GroupBenefitReturn)
  | positionsClosing (facts : ClosingYear)
  | forwardJoint (facts : ForwardFiling)
  | debtHolders (facts : DebtInvestor)
  | foreignPortfolio (facts : HolderPortfolio)
  | scheduleJForms (facts : FarmElection)
  | revisedTaxYears (facts : OneItemRelief)
  | fleetAssessment (facts : FleetYear)
  | insolvencyStart (facts : InsolventResident)
  | placeReturns (facts : LocalInvestor)
  | complianceForms (facts : FATCAPayment)
  | skipAssessment (facts : SkipTaxCase)
  | nextTransferTax (facts : ExemptTrustTax)
  | annualExpats (facts : AnnualCovered)
  | privateGrant (facts : EquityAndTerm)
  | payerAmounts (facts : NonWageReturn)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | withholdOnPayments (v : Judgments CreditEffect)
  | acquiredRights (v : Judgments CreditEffect)
  | financedPolicies (v : Judgments CreditEffect)
  | ordinaryVoucher (v : Judgments CreditEffect)
  | insuredEmployees (v : Judgments CreditEffect)
  | employerRecords (v : Judgments CreditEffect)
  | securityClosings (v : Judgments TradeEffect)
  | futuresRecognition (v : Judgments TradeEffect)
  | syntheticResults (v : Judgments TradeEffect)
  | issuePrices (v : Judgments TradeEffect)
  | bondDiscount (v : Judgments TradeEffect)
  | billIncome (v : Judgments TradeEffect)
  | stripPurchases (v : Judgments TradeEffect)
  | fundDefinitions (v : Judgments TradeEffect)
  | excessReturns (v : Judgments TradeEffect)
  | qefObligations (v : Judgments TradeEffect)
  | foreignMark (v : Judgments TradeEffect)
  | farmAndFish (v : Judgments TradeEffect)
  | errorYears (v : Judgments TradeEffect)
  | recoveredProperty (v : Judgments TradeEffect)
  | vesselElections (v : Judgments TradeEffect)
  | freightReturns (v : Judgments TradeEffect)
  | bankruptEntities (v : Judgments TradeEffect)
  | opportunityZones (v : Judgments TradeEffect)
  | fatcaIncome (v : Judgments TradeEffect)
  | beneficiaryInterests (v : Judgments TradeEffect)
  | skipTax (v : Judgments TradeEffect)
  | skipExemption (v : Judgments TradeEffect)
  | coveredReceipts (v : Judgments TradeEffect)
  | familyAssets (v : Judgments TradeEffect)
  | nonWageTax (v : Judgments TradeEffect)
  | paydayJoint (v : WageHouseholdResults)
  | ordinaryCostsJoint (v : ExpenseFilingResult)
  | lifeEmployerJoint (v : EmployeeBenefitsReturn)
  | positionsClosing (v : TaxedPositions)
  | forwardJoint (v : ForwardResults)
  | debtHolders (v : DebtInvestorResult)
  | foreignPortfolio (v : PortfolioTax)
  | scheduleJForms (v : FarmerTaxes)
  | revisedTaxYears (v : CorrectionsDue)
  | fleetAssessment (v : CompanyTonnage)
  | insolvencyStart (v : DebtorFiled)
  | placeReturns (v : AnnualZoneRate)
  | complianceForms (v : OffshoreCharge)
  | skipAssessment (v : SkipReport)
  | nextTransferTax (v : ExemptTrustAssessment)
  | annualExpats (v : CoveredReport)
  | privateGrant (v : EquityGiftResult)
  | payerAmounts (v : PayeeResult)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .withholdOnPayments x => ByText.fromRule .withholdOnPayments
      (ReturnsAndCollectionLaw.resolve (withholdOnPaymentsRule c.label) x) _ (withholdOnPayments_cases c.label x)
  | .acquiredRights x => ByText.fromRule .acquiredRights
      (ReturnsAndCollectionLaw.resolve (acquiredRightsRule c.label) x) _ (acquiredRights_cases c.label x)
  | .financedPolicies x => ByText.fromRule .financedPolicies
      (ReturnsAndCollectionLaw.resolve (financedPoliciesRule c.label) x) _ (financedPolicies_cases c.label x)
  | .ordinaryVoucher x => ByText.fromRule .ordinaryVoucher
      (ReturnsAndCollectionLaw.resolve (ordinaryVoucherRule c.label) x) _ (ordinaryVoucher_cases c.label x)
  | .insuredEmployees x => ByText.fromRule .insuredEmployees
      (ReturnsAndCollectionLaw.resolve (insuredEmployeesRule c.label) x) _ (insuredEmployees_cases c.label x)
  | .employerRecords x => ByText.fromRule .employerRecords
      (ReturnsAndCollectionLaw.resolve (employerRecordsRule c.label) x) _ (employerRecords_cases c.label x)
  | .securityClosings x => ByText.fromRule .securityClosings
      (ReturnsAndCollectionLaw.resolve (securityClosingsRule c.label) x) _ (securityClosings_cases c.label x)
  | .futuresRecognition x => ByText.fromRule .futuresRecognition
      (ReturnsAndCollectionLaw.resolve (futuresRecognitionRule c.label) x) _ (futuresRecognition_cases c.label x)
  | .syntheticResults x => ByText.fromRule .syntheticResults
      (ReturnsAndCollectionLaw.resolve (syntheticResultsRule c.label) x) _ (syntheticResults_cases c.label x)
  | .issuePrices x => ByText.fromRule .issuePrices
      (ReturnsAndCollectionLaw.resolve (issuePricesRule c.label) x) _ (issuePrices_cases c.label x)
  | .bondDiscount x => ByText.fromRule .bondDiscount
      (ReturnsAndCollectionLaw.resolve (bondDiscountRule c.label) x) _ (bondDiscount_cases c.label x)
  | .billIncome x => ByText.fromRule .billIncome
      (ReturnsAndCollectionLaw.resolve (billIncomeRule c.label) x) _ (billIncome_cases c.label x)
  | .stripPurchases x => ByText.fromRule .stripPurchases
      (ReturnsAndCollectionLaw.resolve (stripPurchasesRule c.label) x) _ (stripPurchases_cases c.label x)
  | .fundDefinitions x => ByText.fromRule .fundDefinitions
      (ReturnsAndCollectionLaw.resolve (fundDefinitionsRule c.label) x) _ (fundDefinitions_cases c.label x)
  | .excessReturns x => ByText.fromRule .excessReturns
      (ReturnsAndCollectionLaw.resolve (excessReturnsRule c.label) x) _ (excessReturns_cases c.label x)
  | .qefObligations x => ByText.fromRule .qefObligations
      (ReturnsAndCollectionLaw.resolve (qefObligationsRule c.label) x) _ (qefObligations_cases c.label x)
  | .foreignMark x => ByText.fromRule .foreignMark
      (ReturnsAndCollectionLaw.resolve (foreignMarkRule c.label) x) _ (foreignMark_cases c.label x)
  | .farmAndFish x => ByText.fromRule .farmAndFish
      (ReturnsAndCollectionLaw.resolve (farmAndFishRule c.label) x) _ (farmAndFish_cases c.label x)
  | .errorYears x => ByText.fromRule .errorYears
      (ReturnsAndCollectionLaw.resolve (errorYearsRule c.label) x) _ (errorYears_cases c.label x)
  | .recoveredProperty x => ByText.fromRule .recoveredProperty
      (ReturnsAndCollectionLaw.resolve (recoveredPropertyRule c.label) x) _ (recoveredProperty_cases c.label x)
  | .vesselElections x => ByText.fromRule .vesselElections
      (ReturnsAndCollectionLaw.resolve (vesselElectionsRule c.label) x) _ (vesselElections_cases c.label x)
  | .freightReturns x => ByText.fromRule .freightReturns
      (ReturnsAndCollectionLaw.resolve (freightReturnsRule c.label) x) _ (freightReturns_cases c.label x)
  | .bankruptEntities x => ByText.fromRule .bankruptEntities
      (ReturnsAndCollectionLaw.resolve (bankruptEntitiesRule c.label) x) _ (bankruptEntities_cases c.label x)
  | .opportunityZones x => ByText.fromRule .opportunityZones
      (ReturnsAndCollectionLaw.resolve (opportunityZonesRule c.label) x) _ (opportunityZones_cases c.label x)
  | .fatcaIncome x => ByText.fromRule .fatcaIncome
      (ReturnsAndCollectionLaw.resolve (fatcaIncomeRule c.label) x) _ (fatcaIncome_cases c.label x)
  | .beneficiaryInterests x => ByText.fromRule .beneficiaryInterests
      (ReturnsAndCollectionLaw.resolve (beneficiaryInterestsRule c.label) x) _ (beneficiaryInterests_cases c.label x)
  | .skipTax x => ByText.fromRule .skipTax
      (ReturnsAndCollectionLaw.resolve (skipTaxRule c.label) x) _ (skipTax_cases c.label x)
  | .skipExemption x => ByText.fromRule .skipExemption
      (ReturnsAndCollectionLaw.resolve (skipExemptionRule c.label) x) _ (skipExemption_cases c.label x)
  | .coveredReceipts x => ByText.fromRule .coveredReceipts
      (ReturnsAndCollectionLaw.resolve (coveredReceiptsRule c.label) x) _ (coveredReceipts_cases c.label x)
  | .familyAssets x => ByText.fromRule .familyAssets
      (ReturnsAndCollectionLaw.resolve (familyAssetsRule c.label) x) _ (familyAssets_cases c.label x)
  | .nonWageTax x => ByText.fromRule .nonWageTax
      (ReturnsAndCollectionLaw.resolve (nonWageTaxRule c.label) x) _ (nonWageTax_cases c.label x)
  | .paydayJoint x => ByText.fromRule .paydayJoint
      (ReturnsAndCollectionLaw.resolve (payrollHouseholdRule c.label) x) _ (payrollHousehold_exact c.label x)
  | .ordinaryCostsJoint x => ByText.fromRule .ordinaryCostsJoint
      (ReturnsAndCollectionLaw.resolve (ordinaryCostsJointRule c.label) x) _ (ordinaryCostsJoint_exact c.label x)
  | .lifeEmployerJoint x => ByText.fromRule .lifeEmployerJoint
      (ReturnsAndCollectionLaw.resolve (lifeIncomeRule c.label) x) _ (lifeIncome_exact c.label x)
  | .positionsClosing x => ByText.fromRule .positionsClosing
      (ReturnsAndCollectionLaw.resolve (closingIncomeRule c.label) x) _ (closingIncome_exact c.label x)
  | .forwardJoint x => ByText.fromRule .forwardJoint
      (ReturnsAndCollectionLaw.resolve (forwardIncomeRule c.label) x) _ (forwardIncome_exact c.label x)
  | .debtHolders x => ByText.fromRule .debtHolders
      (ReturnsAndCollectionLaw.resolve (investorInterestRule c.label) x) _ (investorInterest_exact c.label x)
  | .foreignPortfolio x => ByText.fromRule .foreignPortfolio
      (ReturnsAndCollectionLaw.resolve (fundReturnsRule c.label) x) _ (fundReturns_exact c.label x)
  | .scheduleJForms x => ByText.fromRule .scheduleJForms
      (ReturnsAndCollectionLaw.resolve (annualFarmerRule c.label) x) _ (annualFarmer_exact c.label x)
  | .revisedTaxYears x => ByText.fromRule .revisedTaxYears
      (ReturnsAndCollectionLaw.resolve (errorYearRemedyRule c.label) x) _ (errorYearRemedy_exact c.label x)
  | .fleetAssessment x => ByText.fromRule .fleetAssessment
      (ReturnsAndCollectionLaw.resolve (fleetReturnsRule c.label) x) _ (fleetReturns_exact c.label x)
  | .insolvencyStart x => ByText.fromRule .insolvencyStart
      (ReturnsAndCollectionLaw.resolve (bankruptcyTaxRule c.label) x) _ (bankruptcyTax_exact c.label x)
  | .placeReturns x => ByText.fromRule .placeReturns
      (ReturnsAndCollectionLaw.resolve (opportunityReturnsRule c.label) x) _ (opportunityReturns_exact c.label x)
  | .complianceForms x => ByText.fromRule .complianceForms
      (ReturnsAndCollectionLaw.resolve (chapterFourPayment c.label) x) _ (chapterFourPayment_exact c.label x)
  | .skipAssessment x => ByText.fromRule .skipAssessment
      (ReturnsAndCollectionLaw.resolve (jointSkipRule c.label) x) _ (jointSkip_exact c.label x)
  | .nextTransferTax x => ByText.fromRule .nextTransferTax
      (ReturnsAndCollectionLaw.resolve (linkedAllocationRule c.label) x) _ (linkedAllocation_exact c.label x)
  | .annualExpats x => ByText.fromRule .annualExpats
      (ReturnsAndCollectionLaw.resolve (annualReceiptRule c.label) x) _ (annualReceipt_exact c.label x)
  | .privateGrant x => ByText.fromRule .privateGrant
      (ReturnsAndCollectionLaw.resolve (familyAssetsJointRule c.label) x) _ (familyAssetsJoint_exact c.label x)
  | .payerAmounts x => ByText.fromRule .payerAmounts
      (ReturnsAndCollectionLaw.resolve (payerReceiptsRule c.label) x) _ (payerReceipts_exact c.label x)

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
end TaxLaw.BusinessCreditsWithholdOnPaymentsLaw
