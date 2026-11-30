import TaxLaw.AdviserGrantExcises
import TaxLaw.AirTransportLevies
import TaxLaw.BenefitContinuationTax
import TaxLaw.BusinessCreditsEmployerFutaTexts
import TaxLaw.BusinessPlanExcises
import TaxLaw.CoalBenefitTrusts
import TaxLaw.CommunicationCharges
import TaxLaw.EmployerHealthLevies
import TaxLaw.EmployerReliefDecisions
import TaxLaw.EmploymentTaxCoverage
import TaxLaw.ExemptConductTax
import TaxLaw.ExemptLobbyComparisons
import TaxLaw.ExpatriatedEquityCharge
import TaxLaw.FactoredAnnuityPayment
import TaxLaw.FamilyEssentialCoverage
import TaxLaw.FoundationDivestiture
import TaxLaw.FoundationPayoutOrder
import TaxLaw.FundDistributionLevies
import TaxLaw.GamingTaxReturns
import TaxLaw.HealthAccountLevies
import TaxLaw.HighwayUseLevies
import TaxLaw.IndividualShareBuyouts
import TaxLaw.InstitutionExciseBills
import TaxLaw.InsurerPremiumCharge
import TaxLaw.PensionAssetCharges
import TaxLaw.PhysicalRemittanceCharge
import TaxLaw.PlanSecuritiesLevies
import TaxLaw.RailRetirementTax
import TaxLaw.RepurchasedStockLevy
import TaxLaw.RestrictedPlanTrade
import TaxLaw.SeaborneCharges
import TaxLaw.StateFundRights
import TaxLaw.TransportSalesLevies
import TaxLaw.UnregisteredIssueCharge
namespace TaxLaw.BusinessCreditsEmployerFutaLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | employerFuta (facts : EmployerFUTAQuestions)
  | stateFunds (facts : FundQuestions)
  | railLevies (facts : RailQuestions)
  | paidRelief (facts : ReliefQuestions)
  | healthOffers (facts : HealthOfferQuestion)
  | essentialCare (facts : FamilyCoverageQuestion)
  | continuationTax (facts : NoticeFailures)
  | charityRelief (facts : ReliefTiers)
  | foundationStatus (facts : FoundationIdentity)
  | distributionDuty (facts : PrivateDistribution)
  | foundationConduct (facts : ConductQuestion)
  | benefitCoal (facts : CoalTrustQuestions)
  | restrictedStake (facts : ControlQuestion)
  | charitableAdvisory (facts : BenefitSanction)
  | campusTaxes (facts : OrganizationCharges)
  | lobbyCharges (facts : LobbyElectionQuestion)
  | employmentCoverage (facts : WageCategoryQuestion)
  | employerPlanTaxes (facts : BusinessPlanIssue)
  | annualAccountTax (facts : PersonalPlanQuestion)
  | allocatedSecurities (facts : PlanSecuritiesIssue)
  | pensionAssetTax (facts : PensionAssetIssue)
  | planDealing (facts : PlanDealingIssue)
  | healthAccountLevies (facts : HealthAccountIssue)
  | fundDistributions (facts : FundDistributionIssue)
  | expatriatedEquity (facts : InversionCompensation)
  | transportSales (facts : TransportTaxIssue)
  | highwayUseTax (facts : HighwayUseIssue)
  | communicationsTax (facts : CommunicationsBillIssue)
  | airExcises (facts : AirItineraryIssue)
  | harborAndVoyage (facts : MarineExciseIssue)
  | remittanceTax (facts : RemittanceIssue)
  | repurchaseDuty (facts : RepurchaseIssue)
  | policyDuty (facts : PolicyDutyIssue)
  | gamingRegime (facts : GamingIssue)
  | sharePremium (facts : GreenmailQuestion)
  | assignedDamages (facts : DamagesQuestion)
  | registeredIssuer (facts : BondChargeQuestion)
  | annualFuta (facts : FUTAReturn)
  | reviewStateUI (facts : ReviewedUIAccount)
  | railroad (facts : RailPeriod)
  | pandemic (facts : QuarterRelief)
  | employerHealth (facts : EmployerHealth)
  | essential (facts : InsuranceFamily)
  | planFailure (facts : NoticeFailures)
  | tiers (facts : ExemptRemedy)
  | foundationScope (facts : CharityAccount)
  | privatePortfolio (facts : AnnualFoundation)
  | conduct (facts : FoundationConduct)
  | coalTrust (facts : LungTrust)
  | holdings (facts : BusinessYear)
  | dafPayment (facts : DonorPayment)
  | campus (facts : CampusExcises)
  | lobby (facts : LobbyYear)
  | jointFicaBase (facts : WageEvent3121)
  | employerPlanTaxesCalc (facts : EmployeePlanDues)
  | annualAccountTaxCalc (facts : AccountExcises)
  | allocatedSecuritiesCalc (facts : StockLevyEvent)
  | pensionAssetTaxCalc (facts : PensionEvents)
  | planDealingCalc (facts : PlanTrade)
  | healthAccountLeviesCalc (facts : HealthAccountTaxes)
  | fundDistributionsCalc (facts : TwoFundTypes)
  | expatriatedEquityCalc (facts : InversionEquity)
  | transportSalesCalc (facts : TransportInvoice)
  | highwayUseTaxCalc (facts : HighwayPeriod)
  | communicationsTaxCalc (facts : PhoneInvoice)
  | airExcisesCalc (facts : AirPayment)
  | harborAndVoyageCalc (facts : ShipCharges)
  | remittanceTaxCalc (facts : RemittanceAmount)
  | repurchaseDutyCalc (facts : BuybackYear)
  | policyDutyCalc (facts : InsurerQuarter)
  | gamingRegimeCalc (facts : WagerYear)
  | sharePremiumCalc (facts : BuyoutHolder)
  | assignedDamagesCalc (facts : FactoredRights)
  | registeredIssuerCalc (facts : BearerBond)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | employerFuta (v : Judgments TradeEffect)
  | stateFunds (v : Judgments TradeEffect)
  | railLevies (v : Judgments TradeEffect)
  | paidRelief (v : Judgments TradeEffect)
  | healthOffers (v : Judgments TradeEffect)
  | essentialCare (v : Judgments TradeEffect)
  | continuationTax (v : Judgments TradeEffect)
  | charityRelief (v : Judgments TradeEffect)
  | foundationStatus (v : Judgments TradeEffect)
  | distributionDuty (v : Judgments TradeEffect)
  | foundationConduct (v : Judgments TradeEffect)
  | benefitCoal (v : Judgments TradeEffect)
  | restrictedStake (v : Judgments TradeEffect)
  | charitableAdvisory (v : Judgments TradeEffect)
  | campusTaxes (v : Judgments TradeEffect)
  | lobbyCharges (v : Judgments TradeEffect)
  | employmentCoverage (v : Judgments TradeEffect)
  | employerPlanTaxes (v : Judgments TradeEffect)
  | annualAccountTax (v : Judgments TradeEffect)
  | allocatedSecurities (v : Judgments TradeEffect)
  | pensionAssetTax (v : Judgments TradeEffect)
  | planDealing (v : Judgments TradeEffect)
  | healthAccountLevies (v : Judgments TradeEffect)
  | fundDistributions (v : Judgments TradeEffect)
  | expatriatedEquity (v : Judgments TradeEffect)
  | transportSales (v : Judgments TradeEffect)
  | highwayUseTax (v : Judgments TradeEffect)
  | communicationsTax (v : Judgments TradeEffect)
  | airExcises (v : Judgments TradeEffect)
  | harborAndVoyage (v : Judgments TradeEffect)
  | remittanceTax (v : Judgments TradeEffect)
  | repurchaseDuty (v : Judgments TradeEffect)
  | policyDuty (v : Judgments TradeEffect)
  | gamingRegime (v : Judgments TradeEffect)
  | sharePremium (v : Judgments TradeEffect)
  | assignedDamages (v : Judgments TradeEffect)
  | registeredIssuer (v : Judgments TradeEffect)
  | annualFuta (v : FUTABalance)
  | reviewStateUI (v : FundResult)
  | railroad (v : RailTaxes)
  | pandemic (v : PeriodRelief)
  | employerHealth (v : HealthBill)
  | essential (v : InsurancePayment)
  | planFailure (v : BenefitsResult)
  | tiers (v : TierSettlement)
  | foundationScope (v : FoundationReach)
  | privatePortfolio (v : DistributionLedger)
  | conduct (v : ConductBills)
  | coalTrust (v : LungTaxes)
  | holdings (v : BusinessHoldingTax)
  | dafPayment (v : DonorAssessment)
  | campus (v : CampusBills)
  | lobby (v : LobbyBill)
  | jointFicaBase (v : TaxOnEvent)
  | employerPlanTaxesCalc (v : Nat)
  | annualAccountTaxCalc (v : Nat)
  | allocatedSecuritiesCalc (v : SharesTax)
  | pensionAssetTaxCalc (v : Nat)
  | planDealingCalc (v : PlanTradeCharge)
  | healthAccountLeviesCalc (v : Nat)
  | fundDistributionsCalc (v : DistributionExcise)
  | expatriatedEquityCalc (v : Nat)
  | transportSalesCalc (v : TransportTax)
  | highwayUseTaxCalc (v : HighwayBill)
  | communicationsTaxCalc (v : TelephoneTax)
  | airExcisesCalc (v : AirReceipt)
  | harborAndVoyageCalc (v : Nat)
  | remittanceTaxCalc (v : RemittancePayable)
  | repurchaseDutyCalc (v : RepurchaseTotal)
  | policyDutyCalc (v : DomesticPremiumExcise)
  | gamingRegimeCalc (v : GamingBill)
  | sharePremiumCalc (v : BuyoutTaxes)
  | assignedDamagesCalc (v : SettlementTaxes)
  | registeredIssuerCalc (v : BearerLiability)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .employerFuta x => ByText.fromRule .employerFuta
      (ReturnsAndCollectionLaw.resolve (employerFutaRule c.label) x) _ (employerFuta_cases c.label x)
  | .stateFunds x => ByText.fromRule .stateFunds
      (ReturnsAndCollectionLaw.resolve (stateFundsRule c.label) x) _ (stateFunds_cases c.label x)
  | .railLevies x => ByText.fromRule .railLevies
      (ReturnsAndCollectionLaw.resolve (railLeviesRule c.label) x) _ (railLevies_cases c.label x)
  | .paidRelief x => ByText.fromRule .paidRelief
      (ReturnsAndCollectionLaw.resolve (paidReliefRule c.label) x) _ (paidRelief_cases c.label x)
  | .healthOffers x => ByText.fromRule .healthOffers
      (ReturnsAndCollectionLaw.resolve (healthOffersRule c.label) x) _ (healthOffers_cases c.label x)
  | .essentialCare x => ByText.fromRule .essentialCare
      (ReturnsAndCollectionLaw.resolve (essentialCareRule c.label) x) _ (essentialCare_cases c.label x)
  | .continuationTax x => ByText.fromRule .continuationTax
      (ReturnsAndCollectionLaw.resolve (continuationTaxRule c.label) x) _ (continuationTax_cases c.label x)
  | .charityRelief x => ByText.fromRule .charityRelief
      (ReturnsAndCollectionLaw.resolve (charityReliefRule c.label) x) _ (charityRelief_cases c.label x)
  | .foundationStatus x => ByText.fromRule .foundationStatus
      (ReturnsAndCollectionLaw.resolve (foundationStatusRule c.label) x) _ (foundationStatus_cases c.label x)
  | .distributionDuty x => ByText.fromRule .distributionDuty
      (ReturnsAndCollectionLaw.resolve (distributionDutyRule c.label) x) _ (distributionDuty_cases c.label x)
  | .foundationConduct x => ByText.fromRule .foundationConduct
      (ReturnsAndCollectionLaw.resolve (foundationConductRule c.label) x) _ (foundationConduct_cases c.label x)
  | .benefitCoal x => ByText.fromRule .benefitCoal
      (ReturnsAndCollectionLaw.resolve (benefitCoalRule c.label) x) _ (benefitCoal_cases c.label x)
  | .restrictedStake x => ByText.fromRule .restrictedStake
      (ReturnsAndCollectionLaw.resolve (restrictedStakeRule c.label) x) _ (restrictedStake_cases c.label x)
  | .charitableAdvisory x => ByText.fromRule .charitableAdvisory
      (ReturnsAndCollectionLaw.resolve (charitableAdvisoryRule c.label) x) _ (charitableAdvisory_cases c.label x)
  | .campusTaxes x => ByText.fromRule .campusTaxes
      (ReturnsAndCollectionLaw.resolve (campusTaxesRule c.label) x) _ (campusTaxes_cases c.label x)
  | .lobbyCharges x => ByText.fromRule .lobbyCharges
      (ReturnsAndCollectionLaw.resolve (lobbyChargesRule c.label) x) _ (lobbyCharges_cases c.label x)
  | .employmentCoverage x => ByText.fromRule .employmentCoverage
      (ReturnsAndCollectionLaw.resolve (employmentCoverageRule c.label) x) _ (employmentCoverage_cases c.label x)
  | .employerPlanTaxes x => ByText.fromRule .employerPlanTaxes
      (ReturnsAndCollectionLaw.resolve (employerPlanTaxesRule c.label) x) _ (employerPlanTaxes_cases c.label x)
  | .annualAccountTax x => ByText.fromRule .annualAccountTax
      (ReturnsAndCollectionLaw.resolve (annualAccountTaxRule c.label) x) _ (annualAccountTax_cases c.label x)
  | .allocatedSecurities x => ByText.fromRule .allocatedSecurities
      (ReturnsAndCollectionLaw.resolve (allocatedSecuritiesRule c.label) x) _ (allocatedSecurities_cases c.label x)
  | .pensionAssetTax x => ByText.fromRule .pensionAssetTax
      (ReturnsAndCollectionLaw.resolve (pensionAssetTaxRule c.label) x) _ (pensionAssetTax_cases c.label x)
  | .planDealing x => ByText.fromRule .planDealing
      (ReturnsAndCollectionLaw.resolve (planDealingRule c.label) x) _ (planDealing_cases c.label x)
  | .healthAccountLevies x => ByText.fromRule .healthAccountLevies
      (ReturnsAndCollectionLaw.resolve (healthAccountLeviesRule c.label) x) _ (healthAccountLevies_cases c.label x)
  | .fundDistributions x => ByText.fromRule .fundDistributions
      (ReturnsAndCollectionLaw.resolve (fundDistributionsRule c.label) x) _ (fundDistributions_cases c.label x)
  | .expatriatedEquity x => ByText.fromRule .expatriatedEquity
      (ReturnsAndCollectionLaw.resolve (expatriatedEquityRule c.label) x) _ (expatriatedEquity_cases c.label x)
  | .transportSales x => ByText.fromRule .transportSales
      (ReturnsAndCollectionLaw.resolve (transportSalesRule c.label) x) _ (transportSales_cases c.label x)
  | .highwayUseTax x => ByText.fromRule .highwayUseTax
      (ReturnsAndCollectionLaw.resolve (highwayUseTaxRule c.label) x) _ (highwayUseTax_cases c.label x)
  | .communicationsTax x => ByText.fromRule .communicationsTax
      (ReturnsAndCollectionLaw.resolve (communicationsTaxRule c.label) x) _ (communicationsTax_cases c.label x)
  | .airExcises x => ByText.fromRule .airExcises
      (ReturnsAndCollectionLaw.resolve (airExcisesRule c.label) x) _ (airExcises_cases c.label x)
  | .harborAndVoyage x => ByText.fromRule .harborAndVoyage
      (ReturnsAndCollectionLaw.resolve (harborAndVoyageRule c.label) x) _ (harborAndVoyage_cases c.label x)
  | .remittanceTax x => ByText.fromRule .remittanceTax
      (ReturnsAndCollectionLaw.resolve (remittanceTaxRule c.label) x) _ (remittanceTax_cases c.label x)
  | .repurchaseDuty x => ByText.fromRule .repurchaseDuty
      (ReturnsAndCollectionLaw.resolve (repurchaseDutyRule c.label) x) _ (repurchaseDuty_cases c.label x)
  | .policyDuty x => ByText.fromRule .policyDuty
      (ReturnsAndCollectionLaw.resolve (policyDutyRule c.label) x) _ (policyDuty_cases c.label x)
  | .gamingRegime x => ByText.fromRule .gamingRegime
      (ReturnsAndCollectionLaw.resolve (gamingRegimeRule c.label) x) _ (gamingRegime_cases c.label x)
  | .sharePremium x => ByText.fromRule .sharePremium
      (ReturnsAndCollectionLaw.resolve (sharePremiumRule c.label) x) _ (sharePremium_cases c.label x)
  | .assignedDamages x => ByText.fromRule .assignedDamages
      (ReturnsAndCollectionLaw.resolve (assignedDamagesRule c.label) x) _ (assignedDamages_cases c.label x)
  | .registeredIssuer x => ByText.fromRule .registeredIssuer
      (ReturnsAndCollectionLaw.resolve (registeredIssuerRule c.label) x) _ (registeredIssuer_cases c.label x)
  | .annualFuta x => ByText.fromRule .annualFuta
      (ReturnsAndCollectionLaw.resolve (filing940Rule c.label) x) _ (filing940_exact c.label x)
  | .reviewStateUI x => ByText.fromRule .reviewStateUI
      (ReturnsAndCollectionLaw.resolve (stateUIJointRule c.label) x) _ (stateUIJoint_exact c.label x)
  | .railroad x => ByText.fromRule .railroad
      (ReturnsAndCollectionLaw.resolve (railMonthlyRule c.label) x) _ (railMonthly_exact c.label x)
  | .pandemic x => ByText.fromRule .pandemic
      (ReturnsAndCollectionLaw.resolve (pandemicReturnRule c.label) x) _ (pandemicReturn_exact c.label x)
  | .employerHealth x => ByText.fromRule .employerHealth
      (ReturnsAndCollectionLaw.resolve (healthLeviesRule c.label) x) _ (healthLevies_exact c.label x)
  | .essential x => ByText.fromRule .essential
      (ReturnsAndCollectionLaw.resolve (essentialReturnsRule c.label) x) _ (essentialReturns_exact c.label x)
  | .planFailure x => ByText.fromRule .planFailure
      (ReturnsAndCollectionLaw.resolve (noticeAssessmentRule c.label) x) _ (noticeAssessment_exact c.label x)
  | .tiers x => ByText.fromRule .tiers
      (ReturnsAndCollectionLaw.resolve (tierSettlementRule c.label) x) _ (tierSettlement_exact c.label x)
  | .foundationScope x => ByText.fromRule .foundationScope
      (ReturnsAndCollectionLaw.resolve (foundationAccountRule c.label) x) _ (foundationAccount_exact c.label x)
  | .privatePortfolio x => ByText.fromRule .privatePortfolio
      (ReturnsAndCollectionLaw.resolve (privatePayoutRule c.label) x) _ (privatePayout_exact c.label x)
  | .conduct x => ByText.fromRule .conduct
      (ReturnsAndCollectionLaw.resolve (conductBillsRule c.label) x) _ (conductBills_exact c.label x)
  | .coalTrust x => ByText.fromRule .coalTrust
      (ReturnsAndCollectionLaw.resolve (coalSettlementRule c.label) x) _ (coalSettlement_exact c.label x)
  | .holdings x => ByText.fromRule .holdings
      (ReturnsAndCollectionLaw.resolve (divestitureTaxRule c.label) x) _ (divestitureTax_exact c.label x)
  | .dafPayment x => ByText.fromRule .dafPayment
      (ReturnsAndCollectionLaw.resolve (combinedDonorRule c.label) x) _ (combinedDonor_exact c.label x)
  | .campus x => ByText.fromRule .campus
      (ReturnsAndCollectionLaw.resolve (institutionBillRule c.label) x) _ (institutionBill_exact c.label x)
  | .lobby x => ByText.fromRule .lobby
      (ReturnsAndCollectionLaw.resolve (lobbyAccountRule c.label) x) _ (lobbyAccount_exact c.label x)
  | .jointFicaBase x => ByText.fromRule .jointFicaBase
      (ReturnsAndCollectionLaw.resolve (jointFicaBaseRule c.label) x) _ (jointFicaBase_exact c.label x)
  | .employerPlanTaxesCalc x => ByText.fromRule .employerPlanTaxesCalc
      (ReturnsAndCollectionLaw.resolve (employerPlanTaxesCalcRule c.label) x) _ (employerPlanTaxesCalc_exact c.label x)
  | .annualAccountTaxCalc x => ByText.fromRule .annualAccountTaxCalc
      (ReturnsAndCollectionLaw.resolve (annualAccountTaxCalcRule c.label) x) _ (annualAccountTaxCalc_exact c.label x)
  | .allocatedSecuritiesCalc x => ByText.fromRule .allocatedSecuritiesCalc
      (ReturnsAndCollectionLaw.resolve (allocatedSecuritiesCalcRule c.label) x) _ (allocatedSecuritiesCalc_exact c.label x)
  | .pensionAssetTaxCalc x => ByText.fromRule .pensionAssetTaxCalc
      (ReturnsAndCollectionLaw.resolve (pensionAssetTaxCalcRule c.label) x) _ (pensionAssetTaxCalc_exact c.label x)
  | .planDealingCalc x => ByText.fromRule .planDealingCalc
      (ReturnsAndCollectionLaw.resolve (planDealingCalcRule c.label) x) _ (planDealingCalc_exact c.label x)
  | .healthAccountLeviesCalc x => ByText.fromRule .healthAccountLeviesCalc
      (ReturnsAndCollectionLaw.resolve (healthAccountLeviesCalcRule c.label) x) _ (healthAccountLeviesCalc_exact c.label x)
  | .fundDistributionsCalc x => ByText.fromRule .fundDistributionsCalc
      (ReturnsAndCollectionLaw.resolve (fundDistributionsCalcRule c.label) x) _ (fundDistributionsCalc_exact c.label x)
  | .expatriatedEquityCalc x => ByText.fromRule .expatriatedEquityCalc
      (ReturnsAndCollectionLaw.resolve (expatriatedEquityCalcRule c.label) x) _ (expatriatedEquityCalc_exact c.label x)
  | .transportSalesCalc x => ByText.fromRule .transportSalesCalc
      (ReturnsAndCollectionLaw.resolve (transportSalesCalcRule c.label) x) _ (transportSalesCalc_exact c.label x)
  | .highwayUseTaxCalc x => ByText.fromRule .highwayUseTaxCalc
      (ReturnsAndCollectionLaw.resolve (highwayUseTaxCalcRule c.label) x) _ (highwayUseTaxCalc_exact c.label x)
  | .communicationsTaxCalc x => ByText.fromRule .communicationsTaxCalc
      (ReturnsAndCollectionLaw.resolve (communicationsTaxCalcRule c.label) x) _ (communicationsTaxCalc_exact c.label x)
  | .airExcisesCalc x => ByText.fromRule .airExcisesCalc
      (ReturnsAndCollectionLaw.resolve (airExcisesCalcRule c.label) x) _ (airExcisesCalc_exact c.label x)
  | .harborAndVoyageCalc x => ByText.fromRule .harborAndVoyageCalc
      (ReturnsAndCollectionLaw.resolve (harborAndVoyageCalcRule c.label) x) _ (harborAndVoyageCalc_exact c.label x)
  | .remittanceTaxCalc x => ByText.fromRule .remittanceTaxCalc
      (ReturnsAndCollectionLaw.resolve (remittanceTaxCalcRule c.label) x) _ (remittanceTaxCalc_exact c.label x)
  | .repurchaseDutyCalc x => ByText.fromRule .repurchaseDutyCalc
      (ReturnsAndCollectionLaw.resolve (repurchaseDutyCalcRule c.label) x) _ (repurchaseDutyCalc_exact c.label x)
  | .policyDutyCalc x => ByText.fromRule .policyDutyCalc
      (ReturnsAndCollectionLaw.resolve (policyDutyCalcRule c.label) x) _ (policyDutyCalc_exact c.label x)
  | .gamingRegimeCalc x => ByText.fromRule .gamingRegimeCalc
      (ReturnsAndCollectionLaw.resolve (gamingRegimeCalcRule c.label) x) _ (gamingRegimeCalc_exact c.label x)
  | .sharePremiumCalc x => ByText.fromRule .sharePremiumCalc
      (ReturnsAndCollectionLaw.resolve (sharePremiumCalcRule c.label) x) _ (sharePremiumCalc_exact c.label x)
  | .assignedDamagesCalc x => ByText.fromRule .assignedDamagesCalc
      (ReturnsAndCollectionLaw.resolve (assignedDamagesCalcRule c.label) x) _ (assignedDamagesCalc_exact c.label x)
  | .registeredIssuerCalc x => ByText.fromRule .registeredIssuerCalc
      (ReturnsAndCollectionLaw.resolve (registeredIssuerCalcRule c.label) x) _ (registeredIssuerCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsEmployerFutaLaw
