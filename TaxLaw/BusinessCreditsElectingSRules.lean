import TaxLaw.AlienAndTerritoryReturns
import TaxLaw.BanksAndLoanBook
import TaxLaw.BusinessCreditsElectingSTexts
import TaxLaw.CaliforniaCoverageReports
import TaxLaw.CommunityAndCampaignIncome
import TaxLaw.CorporateEarningsAndControl
import TaxLaw.EnterpriseAreaAssessment
import TaxLaw.ExchangeInstruments
import TaxLaw.ExemptionByCategory
import TaxLaw.ForeignRealtyAndPartners
import TaxLaw.InsurerHousingReturns
import TaxLaw.IssueCapAndApproval
import TaxLaw.MembersAndCertificates
import TaxLaw.MineAndWellAccounts
import TaxLaw.MunicipalArbitrageChecks
import TaxLaw.MunicipalBondReporting
import TaxLaw.OverseasIncomeAndAgent
import TaxLaw.OwnerMortgageProgram
import TaxLaw.PrivateFinancingAndFacilities
import TaxLaw.TaxFromSElection
import TaxLaw.UnrelatedTradeLedger
namespace TaxLaw.BusinessCreditsElectingSLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | electingS (facts : ElectingSQuestion)
  | sOwnersTax (facts : SOwnersTaxQuestion)
  | perUnitRetains (facts : PerUnitRetainsQuestion)
  | zoneMeasures (facts : ZoneMeasuresQuestion)
  | groupTaxLinks (facts : GroupTaxLinksQuestion)
  | regulatedBanks (facts : RegulatedBanksQuestion)
  | territoryIncome (facts : TerritoryIncomeQuestion)
  | extractionByOwner (facts : ExtractionByOwnerQuestion)
  | foreignIncomeAgent (facts : ForeignIncomeAgentQuestion)
  | foreignRealty (facts : ForeignRealtyQuestion)
  | exchangeInstrument (facts : ExchangeInstrumentQuestion)
  | exemptStatus (facts : ExemptStatusQuestion)
  | body501 (facts : Body501Question)
  | specialCommunityIncome (facts : SpecialCommunityIncomeQuestion)
  | exemptUBIT (facts : ExemptUBITQuestion)
  | exemptIssues (facts : ExemptIssuesQuestion)
  | mortgageRevenue (facts : MortgageRevenueQuestion)
  | municipalCredits (facts : MunicipalCreditsQuestion)
  | capAndApproval (facts : CapAndApprovalQuestion)
  | arbitrageReview (facts : ArbitrageReviewQuestion)
  | municipalReporting (facts : MunicipalReportingQuestion)
  | stateMandateReview (facts : StateMandateReviewQuestion)
  | insurerAllowances (facts : InsurerAllowancesQuestion)
  | electingSCalc (facts : SElectionFacts)
  | sOwnersTaxCalc (facts : SOwnerBooks)
  | perUnitRetainsCalc (facts : IssuerCase)
  | zoneMeasuresCalc (facts : EnterpriseSelection)
  | groupTaxLinksCalc (facts : GroupLedgerInputs)
  | regulatedBanksCalc (facts : LoanInstitution)
  | territoryIncomeCalc (facts : AlienPersonalFlows)
  | extractionByOwnerCalc (facts : MineAccount)
  | foreignIncomeAgentCalc (facts : SourceCharge)
  | foreignRealtyCalc (facts : RealtyFlowInputs)
  | exchangeInstrumentCalc (facts : ExchangeComputation)
  | exemptStatusCalc (facts : StatusLedger)
  | body501Calc (facts : OrganizationalFacts)
  | specialCommunityIncomeCalc (facts : CommunityAccounts)
  | exemptUBITCalc (facts : TradeStatement)
  | exemptIssuesCalc (facts : PrivateIssuance)
  | mortgageRevenueCalc (facts : IssueHousing)
  | municipalCreditsCalc (facts : ProgramSources)
  | capAndApprovalCalc (facts : VolumeAndConsent)
  | arbitrageReviewCalc (facts : ArbitrageFacts)
  | municipalReportingCalc (facts : MunicipalInformation)
  | stateMandateReviewCalc (facts : CombinedCoverage)
  | insurerAllowancesCalc (facts : InsuranceAwards)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | electingS (v : Judgments TradeEffect)
  | sOwnersTax (v : Judgments TradeEffect)
  | perUnitRetains (v : Judgments TradeEffect)
  | zoneMeasures (v : Judgments TradeEffect)
  | groupTaxLinks (v : Judgments TradeEffect)
  | regulatedBanks (v : Judgments TradeEffect)
  | territoryIncome (v : Judgments TradeEffect)
  | extractionByOwner (v : Judgments TradeEffect)
  | foreignIncomeAgent (v : Judgments TradeEffect)
  | foreignRealty (v : Judgments TradeEffect)
  | exchangeInstrument (v : Judgments TradeEffect)
  | exemptStatus (v : Judgments TradeEffect)
  | body501 (v : Judgments TradeEffect)
  | specialCommunityIncome (v : Judgments TradeEffect)
  | exemptUBIT (v : Judgments TradeEffect)
  | exemptIssues (v : Judgments TradeEffect)
  | mortgageRevenue (v : Judgments TradeEffect)
  | municipalCredits (v : Judgments TradeEffect)
  | capAndApproval (v : Judgments TradeEffect)
  | arbitrageReview (v : Judgments TradeEffect)
  | municipalReporting (v : Judgments TradeEffect)
  | stateMandateReview (v : Judgments TradeEffect)
  | insurerAllowances (v : Judgments TradeEffect)
  | electingSCalc (v : SElectionSummary)
  | sOwnersTaxCalc (v : MemberTaxation)
  | perUnitRetainsCalc (v : IssuerAccount)
  | zoneMeasuresCalc (v : DevelopmentZone)
  | groupTaxLinksCalc (v : GroupBookTotals)
  | regulatedBanksCalc (v : InstitutionalIncome)
  | territoryIncomeCalc (v : NonresidentAllowances)
  | extractionByOwnerCalc (v : OwnerDepletion)
  | foreignIncomeAgentCalc (v : PaymentAccounts)
  | foreignRealtyCalc (v : RealtyFlowDecision)
  | exchangeInstrumentCalc (v : CurrencyResults)
  | exemptStatusCalc (v : NonprofitStatusReport)
  | body501Calc (v : ClassificationReport)
  | specialCommunityIncomeCalc (v : CommunityFindings)
  | exemptUBITCalc (v : TradeTaxReport)
  | exemptIssuesCalc (v : SpecialIssues)
  | mortgageRevenueCalc (v : HousingBondAnswer)
  | municipalCreditsCalc (v : PrivateProgramAmounts)
  | capAndApprovalCalc (v : AllocatedFinance)
  | arbitrageReviewCalc (v : ArbitrageResults)
  | municipalReportingCalc (v : InterestConditions)
  | stateMandateReviewCalc (v : SharedPenaltyResult)
  | insurerAllowancesCalc (v : InsuranceCredits)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .electingS x => ByText.fromRule .electingS
      (ReturnsAndCollectionLaw.resolve (electingSRule c.label) x) _ (electingS_cases c.label x)
  | .sOwnersTax x => ByText.fromRule .sOwnersTax
      (ReturnsAndCollectionLaw.resolve (sOwnersTaxRule c.label) x) _ (sOwnersTax_cases c.label x)
  | .perUnitRetains x => ByText.fromRule .perUnitRetains
      (ReturnsAndCollectionLaw.resolve (perUnitRetainsRule c.label) x) _ (perUnitRetains_cases c.label x)
  | .zoneMeasures x => ByText.fromRule .zoneMeasures
      (ReturnsAndCollectionLaw.resolve (zoneMeasuresRule c.label) x) _ (zoneMeasures_cases c.label x)
  | .groupTaxLinks x => ByText.fromRule .groupTaxLinks
      (ReturnsAndCollectionLaw.resolve (groupTaxLinksRule c.label) x) _ (groupTaxLinks_cases c.label x)
  | .regulatedBanks x => ByText.fromRule .regulatedBanks
      (ReturnsAndCollectionLaw.resolve (regulatedBanksRule c.label) x) _ (regulatedBanks_cases c.label x)
  | .territoryIncome x => ByText.fromRule .territoryIncome
      (ReturnsAndCollectionLaw.resolve (territoryIncomeRule c.label) x) _ (territoryIncome_cases c.label x)
  | .extractionByOwner x => ByText.fromRule .extractionByOwner
      (ReturnsAndCollectionLaw.resolve (extractionByOwnerRule c.label) x) _ (extractionByOwner_cases c.label x)
  | .foreignIncomeAgent x => ByText.fromRule .foreignIncomeAgent
      (ReturnsAndCollectionLaw.resolve (foreignIncomeAgentRule c.label) x) _ (foreignIncomeAgent_cases c.label x)
  | .foreignRealty x => ByText.fromRule .foreignRealty
      (ReturnsAndCollectionLaw.resolve (foreignRealtyRule c.label) x) _ (foreignRealty_cases c.label x)
  | .exchangeInstrument x => ByText.fromRule .exchangeInstrument
      (ReturnsAndCollectionLaw.resolve (exchangeInstrumentRule c.label) x) _ (exchangeInstrument_cases c.label x)
  | .exemptStatus x => ByText.fromRule .exemptStatus
      (ReturnsAndCollectionLaw.resolve (exemptStatusRule c.label) x) _ (exemptStatus_cases c.label x)
  | .body501 x => ByText.fromRule .body501
      (ReturnsAndCollectionLaw.resolve (body501Rule c.label) x) _ (body501_cases c.label x)
  | .specialCommunityIncome x => ByText.fromRule .specialCommunityIncome
      (ReturnsAndCollectionLaw.resolve (specialCommunityIncomeRule c.label) x) _ (specialCommunityIncome_cases c.label x)
  | .exemptUBIT x => ByText.fromRule .exemptUBIT
      (ReturnsAndCollectionLaw.resolve (exemptUBITRule c.label) x) _ (exemptUBIT_cases c.label x)
  | .exemptIssues x => ByText.fromRule .exemptIssues
      (ReturnsAndCollectionLaw.resolve (exemptIssuesRule c.label) x) _ (exemptIssues_cases c.label x)
  | .mortgageRevenue x => ByText.fromRule .mortgageRevenue
      (ReturnsAndCollectionLaw.resolve (mortgageRevenueRule c.label) x) _ (mortgageRevenue_cases c.label x)
  | .municipalCredits x => ByText.fromRule .municipalCredits
      (ReturnsAndCollectionLaw.resolve (municipalCreditsRule c.label) x) _ (municipalCredits_cases c.label x)
  | .capAndApproval x => ByText.fromRule .capAndApproval
      (ReturnsAndCollectionLaw.resolve (capAndApprovalRule c.label) x) _ (capAndApproval_cases c.label x)
  | .arbitrageReview x => ByText.fromRule .arbitrageReview
      (ReturnsAndCollectionLaw.resolve (arbitrageReviewRule c.label) x) _ (arbitrageReview_cases c.label x)
  | .municipalReporting x => ByText.fromRule .municipalReporting
      (ReturnsAndCollectionLaw.resolve (municipalReportingRule c.label) x) _ (municipalReporting_cases c.label x)
  | .stateMandateReview x => ByText.fromRule .stateMandateReview
      (ReturnsAndCollectionLaw.resolve (stateMandateReviewRule c.label) x) _ (stateMandateReview_cases c.label x)
  | .insurerAllowances x => ByText.fromRule .insurerAllowances
      (ReturnsAndCollectionLaw.resolve (insurerAllowancesRule c.label) x) _ (insurerAllowances_cases c.label x)
  | .electingSCalc x => ByText.fromRule .electingSCalc
      (ReturnsAndCollectionLaw.resolve (electingSCalcRule c.label) x) _ (electingSCalc_exact c.label x)
  | .sOwnersTaxCalc x => ByText.fromRule .sOwnersTaxCalc
      (ReturnsAndCollectionLaw.resolve (sOwnersTaxCalcRule c.label) x) _ (sOwnersTaxCalc_exact c.label x)
  | .perUnitRetainsCalc x => ByText.fromRule .perUnitRetainsCalc
      (ReturnsAndCollectionLaw.resolve (perUnitRetainsCalcRule c.label) x) _ (perUnitRetainsCalc_exact c.label x)
  | .zoneMeasuresCalc x => ByText.fromRule .zoneMeasuresCalc
      (ReturnsAndCollectionLaw.resolve (zoneMeasuresCalcRule c.label) x) _ (zoneMeasuresCalc_exact c.label x)
  | .groupTaxLinksCalc x => ByText.fromRule .groupTaxLinksCalc
      (ReturnsAndCollectionLaw.resolve (groupTaxLinksCalcRule c.label) x) _ (groupTaxLinksCalc_exact c.label x)
  | .regulatedBanksCalc x => ByText.fromRule .regulatedBanksCalc
      (ReturnsAndCollectionLaw.resolve (regulatedBanksCalcRule c.label) x) _ (regulatedBanksCalc_exact c.label x)
  | .territoryIncomeCalc x => ByText.fromRule .territoryIncomeCalc
      (ReturnsAndCollectionLaw.resolve (territoryIncomeCalcRule c.label) x) _ (territoryIncomeCalc_exact c.label x)
  | .extractionByOwnerCalc x => ByText.fromRule .extractionByOwnerCalc
      (ReturnsAndCollectionLaw.resolve (extractionByOwnerCalcRule c.label) x) _ (extractionByOwnerCalc_exact c.label x)
  | .foreignIncomeAgentCalc x => ByText.fromRule .foreignIncomeAgentCalc
      (ReturnsAndCollectionLaw.resolve (foreignIncomeAgentCalcRule c.label) x) _ (foreignIncomeAgentCalc_exact c.label x)
  | .foreignRealtyCalc x => ByText.fromRule .foreignRealtyCalc
      (ReturnsAndCollectionLaw.resolve (foreignRealtyCalcRule c.label) x) _ (foreignRealtyCalc_exact c.label x)
  | .exchangeInstrumentCalc x => ByText.fromRule .exchangeInstrumentCalc
      (ReturnsAndCollectionLaw.resolve (exchangeInstrumentCalcRule c.label) x) _ (exchangeInstrumentCalc_exact c.label x)
  | .exemptStatusCalc x => ByText.fromRule .exemptStatusCalc
      (ReturnsAndCollectionLaw.resolve (exemptStatusCalcRule c.label) x) _ (exemptStatusCalc_exact c.label x)
  | .body501Calc x => ByText.fromRule .body501Calc
      (ReturnsAndCollectionLaw.resolve (body501CalcRule c.label) x) _ (body501Calc_exact c.label x)
  | .specialCommunityIncomeCalc x => ByText.fromRule .specialCommunityIncomeCalc
      (ReturnsAndCollectionLaw.resolve (specialCommunityIncomeCalcRule c.label) x) _ (specialCommunityIncomeCalc_exact c.label x)
  | .exemptUBITCalc x => ByText.fromRule .exemptUBITCalc
      (ReturnsAndCollectionLaw.resolve (exemptUBITCalcRule c.label) x) _ (exemptUBITCalc_exact c.label x)
  | .exemptIssuesCalc x => ByText.fromRule .exemptIssuesCalc
      (ReturnsAndCollectionLaw.resolve (exemptIssuesCalcRule c.label) x) _ (exemptIssuesCalc_exact c.label x)
  | .mortgageRevenueCalc x => ByText.fromRule .mortgageRevenueCalc
      (ReturnsAndCollectionLaw.resolve (mortgageRevenueCalcRule c.label) x) _ (mortgageRevenueCalc_exact c.label x)
  | .municipalCreditsCalc x => ByText.fromRule .municipalCreditsCalc
      (ReturnsAndCollectionLaw.resolve (municipalCreditsCalcRule c.label) x) _ (municipalCreditsCalc_exact c.label x)
  | .capAndApprovalCalc x => ByText.fromRule .capAndApprovalCalc
      (ReturnsAndCollectionLaw.resolve (capAndApprovalCalcRule c.label) x) _ (capAndApprovalCalc_exact c.label x)
  | .arbitrageReviewCalc x => ByText.fromRule .arbitrageReviewCalc
      (ReturnsAndCollectionLaw.resolve (arbitrageReviewCalcRule c.label) x) _ (arbitrageReviewCalc_exact c.label x)
  | .municipalReportingCalc x => ByText.fromRule .municipalReportingCalc
      (ReturnsAndCollectionLaw.resolve (municipalReportingCalcRule c.label) x) _ (municipalReportingCalc_exact c.label x)
  | .stateMandateReviewCalc x => ByText.fromRule .stateMandateReviewCalc
      (ReturnsAndCollectionLaw.resolve (stateMandateReviewCalcRule c.label) x) _ (stateMandateReviewCalc_exact c.label x)
  | .insurerAllowancesCalc x => ByText.fromRule .insurerAllowancesCalc
      (ReturnsAndCollectionLaw.resolve (insurerAllowancesCalcRule c.label) x) _ (insurerAllowancesCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsElectingSLaw
