import TaxLaw.BusinessCreditsEmployerFutaRules
namespace TaxLaw.BusinessCreditsEmployerFutaLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def employerFutaCode : EmployerFUTAQuestions → Code
  | .charge .. => .charge
  | .credit .. => .credit
  | .experience .. => .experience
  | .work .. => .work
  | .deemed .. => .deemed
  | .immunity .. => .immunity
  | .citation .. => .citation

theorem employerFuta_every_paragraph (x : EmployerFUTAQuestions) :
    coveredRows (employerFutaPlan x) (employerFutaCode x).words ∧
    consequence ⟨employerFutaCode x,some true,.employerFuta x⟩ = .effect (.employerFuta (decidePlan (employerFutaPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateFundsCode : FundQuestions → Code
  | .claim .. => .claim
  | .authority .. => .authority
  | .otherEmployer .. => .otherEmployer
  | .review .. => .review

theorem stateFunds_every_paragraph (x : FundQuestions) :
    coveredRows (stateFundsPlan x) (stateFundsCode x).words ∧
    consequence ⟨stateFundsCode x,some true,.stateFunds x⟩ = .effect (.stateFunds (decidePlan (stateFundsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def railLeviesCode : RailQuestions → Code
  | .employee .. => .employee
  | .collection .. => .collection
  | .official .. => .official
  | .unionEarnings .. => .unionEarnings
  | .carrier .. => .carrier
  | .scope .. => .scope
  | .compulsion .. => .compulsion
  | .name .. => .name
  | .account .. => .account
  | .recovery .. => .recovery
  | .coverage .. => .coverage

theorem railLevies_every_paragraph (x : RailQuestions) :
    coveredRows (railLeviesPlan x) (railLeviesCode x).words ∧
    consequence ⟨railLeviesCode x,some true,.railLevies x⟩ = .effect (.railLevies (decidePlan (railLeviesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def paidReliefCode : ReliefQuestions → Code
  | .sick .. => .sick
  | .family .. => .family
  | .increase .. => .increase
  | .retention .. => .retention

theorem paidRelief_every_paragraph (x : ReliefQuestions) :
    coveredRows (paidReliefPlan x) (paidReliefCode x).words ∧
    consequence ⟨paidReliefCode x,some true,.paidRelief x⟩ = .effect (.paidRelief (decidePlan (paidReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def healthOffersCode : HealthOfferQuestion → Code
  | .policy .. => .policy
  | .plan .. => .plan
  | .exclusion .. => .exclusion
  | .offer .. => .offer
  | .coordination .. => .coordination

theorem healthOffers_every_paragraph (x : HealthOfferQuestion) :
    coveredRows (healthOffersPlan x) (healthOffersCode x).words ∧
    consequence ⟨healthOffersCode x,some true,.healthOffers x⟩ = .effect (.healthOffers (decidePlan (healthOffersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def essentialCareCode : FamilyCoverageQuestion → Code
  | .household .. => .household

theorem essentialCare_every_paragraph (x : FamilyCoverageQuestion) :
    coveredRows (essentialCarePlan x) (essentialCareCode x).words ∧
    consequence ⟨essentialCareCode x,some true,.essentialCare x⟩ = .effect (.essentialCare (decidePlan (essentialCarePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def continuationTaxCode : NoticeFailures → Code
  | .cobra .. => .cobra
  | .health .. => .health
  | .pension .. => .pension

theorem continuationTax_every_paragraph (x : NoticeFailures) :
    coveredRows (continuationTaxPlan x) (continuationTaxCode x).words ∧
    consequence ⟨continuationTaxCode x,some true,.continuationTax x⟩ = .effect (.continuationTax (decidePlan (continuationTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def charityReliefCode : ReliefTiers → Code
  | .second .. => .second
  | .first .. => .first
  | .definition .. => .definition

theorem charityRelief_every_paragraph (x : ReliefTiers) :
    coveredRows (charityReliefPlan x) (charityReliefCode x).words ∧
    consequence ⟨charityReliefCode x,some true,.charityRelief x⟩ = .effect (.charityRelief (decidePlan (charityReliefPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foundationStatusCode : FoundationIdentity → Code
  | .investment .. => .investment
  | .parties .. => .parties
  | .trust .. => .trust
  | .foreign .. => .foreign

theorem foundationStatus_every_paragraph (x : FoundationIdentity) :
    coveredRows (foundationStatusPlan x) (foundationStatusCode x).words ∧
    consequence ⟨foundationStatusCode x,some true,.foundationStatus x⟩ = .effect (.foundationStatus (decidePlan (foundationStatusPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def distributionDutyCode : PrivateDistribution → Code
  | .payout .. => .payout

theorem distributionDuty_every_paragraph (x : PrivateDistribution) :
    coveredRows (distributionDutyPlan x) (distributionDutyCode x).words ∧
    consequence ⟨distributionDutyCode x,some true,.distributionDuty x⟩ = .effect (.distributionDuty (decidePlan (distributionDutyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foundationConductCode : ConductQuestion → Code
  | .self .. => .self
  | .risk .. => .risk
  | .expenditure .. => .expenditure
  | .campaign .. => .campaign

theorem foundationConduct_every_paragraph (x : ConductQuestion) :
    coveredRows (foundationConductPlan x) (foundationConductCode x).words ∧
    consequence ⟨foundationConductCode x,some true,.foundationConduct x⟩ = .effect (.foundationConduct (decidePlan (foundationConductPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def benefitCoalCode : CoalTrustQuestions → Code
  | .deal .. => .deal
  | .spent .. => .spent
  | .excess .. => .excess

theorem benefitCoal_every_paragraph (x : CoalTrustQuestions) :
    coveredRows (benefitCoalPlan x) (benefitCoalCode x).words ∧
    consequence ⟨benefitCoalCode x,some true,.benefitCoal x⟩ = .effect (.benefitCoal (decidePlan (benefitCoalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def restrictedStakeCode : ControlQuestion → Code
  | .holdings .. => .holdings

theorem restrictedStake_every_paragraph (x : ControlQuestion) :
    coveredRows (restrictedStakePlan x) (restrictedStakeCode x).words ∧
    consequence ⟨restrictedStakeCode x,some true,.restrictedStake x⟩ = .effect (.restrictedStake (decidePlan (restrictedStakePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def charitableAdvisoryCode : BenefitSanction → Code
  | .transfer .. => .transfer
  | .distribution .. => .distribution
  | .advice .. => .advice

theorem charitableAdvisory_every_paragraph (x : BenefitSanction) :
    coveredRows (charitableAdvisoryPlan x) (charitableAdvisoryCode x).words ∧
    consequence ⟨charitableAdvisoryCode x,some true,.charitableAdvisory x⟩ = .effect (.charitableAdvisory (decidePlan (charitableAdvisoryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def campusTaxesCode : OrganizationCharges → Code
  | .pay .. => .pay
  | .listed .. => .listed
  | .endowment .. => .endowment

theorem campusTaxes_every_paragraph (x : OrganizationCharges) :
    coveredRows (campusTaxesPlan x) (campusTaxesCode x).words ∧
    consequence ⟨campusTaxesCode x,some true,.campusTaxes x⟩ = .effect (.campusTaxes (decidePlan (campusTaxesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def lobbyChargesCode : LobbyElectionQuestion → Code
  | .electing .. => .electing
  | .nonelected .. => .nonelected

theorem lobbyCharges_every_paragraph (x : LobbyElectionQuestion) :
    coveredRows (lobbyChargesPlan x) (lobbyChargesCode x).words ∧
    consequence ⟨lobbyChargesCode x,some true,.lobbyCharges x⟩ = .effect (.lobbyCharges (decidePlan (lobbyChargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def employmentCoverageCode : WageCategoryQuestion → Code
  | .wageCategory .. => .wageCategory

theorem employmentCoverage_every_paragraph (x : WageCategoryQuestion) :
    coveredRows (employmentCoveragePlan x) (employmentCoverageCode x).words ∧
    consequence ⟨employmentCoverageCode x,some true,.employmentCoverage x⟩ = .effect (.employmentCoverage (decidePlan (employmentCoveragePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def employerPlanTaxesCode : BusinessPlanIssue → Code
  | .employerExcess .. => .employerExcess
  | .welfareDisqualification .. => .welfareDisqualification
  | .electedFringes .. => .electedFringes
  | .testFailure .. => .testFailure

theorem employerPlanTaxes_every_paragraph (x : BusinessPlanIssue) :
    coveredRows (employerPlanTaxesPlan x) (employerPlanTaxesCode x).words ∧
    consequence ⟨employerPlanTaxesCode x,some true,.employerPlanTaxes x⟩ = .effect (.employerPlanTaxes (decidePlan (employerPlanTaxesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def annualAccountTaxCode : PersonalPlanQuestion → Code
  | .excessAccounts .. => .excessAccounts
  | .missedDraws .. => .missedDraws

theorem annualAccountTax_every_paragraph (x : PersonalPlanQuestion) :
    coveredRows (annualAccountTaxPlan x) (annualAccountTaxCode x).words ∧
    consequence ⟨annualAccountTaxCode x,some true,.annualAccountTax x⟩ = .effect (.annualAccountTax (decidePlan (annualAccountTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def allocatedSecuritiesCode : PlanSecuritiesIssue → Code
  | .stockSales .. => .stockSales
  | .stockAllocations .. => .stockAllocations

theorem allocatedSecurities_every_paragraph (x : PlanSecuritiesIssue) :
    coveredRows (allocatedSecuritiesPlan x) (allocatedSecuritiesCode x).words ∧
    consequence ⟨allocatedSecuritiesCode x,some true,.allocatedSecurities x⟩ = .effect (.allocatedSecurities (decidePlan (allocatedSecuritiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def pensionAssetTaxCode : PensionAssetIssue → Code
  | .shortage .. => .shortage
  | .returnedPlanAssets .. => .returnedPlanAssets

theorem pensionAssetTax_every_paragraph (x : PensionAssetIssue) :
    coveredRows (pensionAssetTaxPlan x) (pensionAssetTaxCode x).words ∧
    consequence ⟨pensionAssetTaxCode x,some true,.pensionAssetTax x⟩ = .effect (.pensionAssetTax (decidePlan (pensionAssetTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def planDealingCode : PlanDealingIssue → Code
  | .barredDealing .. => .barredDealing

theorem planDealing_every_paragraph (x : PlanDealingIssue) :
    coveredRows (planDealingPlan x) (planDealingCode x).words ∧
    consequence ⟨planDealingCode x,some true,.planDealing x⟩ = .effect (.planDealing (decidePlan (planDealingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def healthAccountLeviesCode : HealthAccountIssue → Code
  | .insuranceFaults .. => .insuranceFaults
  | .msaParity .. => .msaParity
  | .hsaParity .. => .hsaParity

theorem healthAccountLevies_every_paragraph (x : HealthAccountIssue) :
    coveredRows (healthAccountLeviesPlan x) (healthAccountLeviesCode x).words ∧
    consequence ⟨healthAccountLeviesCode x,some true,.healthAccountLevies x⟩ = .effect (.healthAccountLevies (decidePlan (healthAccountLeviesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fundDistributionsCode : FundDistributionIssue → Code
  | .reitObligation .. => .reitObligation
  | .ricObligation .. => .ricObligation

theorem fundDistributions_every_paragraph (x : FundDistributionIssue) :
    coveredRows (fundDistributionsPlan x) (fundDistributionsCode x).words ∧
    consequence ⟨fundDistributionsCode x,some true,.fundDistributions x⟩ = .effect (.fundDistributions (decidePlan (fundDistributionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def expatriatedEquityCode : InversionCompensation → Code
  | .inversionEquity .. => .inversionEquity

theorem expatriatedEquity_every_paragraph (x : InversionCompensation) :
    coveredRows (expatriatedEquityPlan x) (expatriatedEquityCode x).words ∧
    consequence ⟨expatriatedEquityCode x,some true,.expatriatedEquity x⟩ = .effect (.expatriatedEquity (decidePlan (expatriatedEquityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def transportSalesCode : TransportTaxIssue → Code
  | .heavySale .. => .heavySale
  | .heavySalePrice .. => .heavySalePrice
  | .heavyDesign .. => .heavyDesign
  | .guzzlerSales .. => .guzzlerSales
  | .tireDispositions .. => .tireDispositions
  | .tireDefinitions .. => .tireDefinitions

theorem transportSales_every_paragraph (x : TransportTaxIssue) :
    coveredRows (transportSalesPlan x) (transportSalesCode x).words ∧
    consequence ⟨transportSalesCode x,some true,.transportSales x⟩ = .effect (.transportSales (decidePlan (transportSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def highwayUseTaxCode : HighwayUseIssue → Code
  | .roadPayment .. => .roadPayment
  | .heavyWeight .. => .heavyWeight
  | .mileageRelief .. => .mileageRelief
  | .roadProcedure .. => .roadProcedure

theorem highwayUseTax_every_paragraph (x : HighwayUseIssue) :
    coveredRows (highwayUseTaxPlan x) (highwayUseTaxCode x).words ∧
    consequence ⟨highwayUseTaxCode x,some true,.highwayUseTax x⟩ = .effect (.highwayUseTax (decidePlan (highwayUseTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def communicationsTaxCode : CommunicationsBillIssue → Code
  | .phoneCharge .. => .phoneCharge
  | .phoneScope .. => .phoneScope
  | .phoneRelief .. => .phoneRelief
  | .phoneSubtotal .. => .phoneSubtotal

theorem communicationsTax_every_paragraph (x : CommunicationsBillIssue) :
    coveredRows (communicationsTaxPlan x) (communicationsTaxCode x).words ∧
    consequence ⟨communicationsTaxCode x,some true,.communicationsTax x⟩ = .effect (.communicationsTax (decidePlan (communicationsTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def airExcisesCode : AirItineraryIssue → Code
  | .journeyTax .. => .journeyTax
  | .taxablePassage .. => .taxablePassage
  | .carrierCollections .. => .carrierCollections
  | .cargoPayment .. => .cargoPayment
  | .cargoScope .. => .cargoScope
  | .aircraftWeight .. => .aircraftWeight
  | .groupAircraft .. => .groupAircraft

theorem airExcises_every_paragraph (x : AirItineraryIssue) :
    coveredRows (airExcisesPlan x) (airExcisesCode x).words ∧
    consequence ⟨airExcisesCode x,some true,.airExcises x⟩ = .effect (.airExcises (decidePlan (airExcisesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def harborAndVoyageCode : MarineExciseIssue → Code
  | .harborFee .. => .harborFee
  | .coveredPort .. => .coveredPort
  | .cruiseFare .. => .cruiseFare
  | .voyageClass .. => .voyageClass

theorem harborAndVoyage_every_paragraph (x : MarineExciseIssue) :
    coveredRows (harborAndVoyagePlan x) (harborAndVoyageCode x).words ∧
    consequence ⟨harborAndVoyageCode x,some true,.harborAndVoyage x⟩ = .effect (.harborAndVoyage (decidePlan (harborAndVoyagePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def remittanceTaxCode : RemittanceIssue → Code
  | .remittedFunds .. => .remittedFunds

theorem remittanceTax_every_paragraph (x : RemittanceIssue) :
    coveredRows (remittanceTaxPlan x) (remittanceTaxCode x).words ∧
    consequence ⟨remittanceTaxCode x,some true,.remittanceTax x⟩ = .effect (.remittanceTax (decidePlan (remittanceTaxPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def repurchaseDutyCode : RepurchaseIssue → Code
  | .purchases4501 .. => .purchases4501

theorem repurchaseDuty_every_paragraph (x : RepurchaseIssue) :
    coveredRows (repurchaseDutyPlan x) (repurchaseDutyCode x).words ∧
    consequence ⟨repurchaseDutyCode x,some true,.repurchaseDuty x⟩ = .effect (.repurchaseDuty (decidePlan (repurchaseDutyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def policyDutyCode : PolicyDutyIssue → Code
  | .insurancePaper .. => .insurancePaper
  | .foreignPolicyRole .. => .foreignPolicyRole
  | .ignoredInsurance .. => .ignoredInsurance

theorem policyDuty_every_paragraph (x : PolicyDutyIssue) :
    coveredRows (policyDutyPlan x) (policyDutyCode x).words ∧
    consequence ⟨policyDutyCode x,some true,.policyDuty x⟩ = .effect (.policyDuty (decidePlan (policyDutyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def gamingRegimeCode : GamingIssue → Code
  | .wagerBase .. => .wagerBase
  | .wagerExempt .. => .wagerExempt
  | .wagerLocation .. => .wagerLocation
  | .occupationTax .. => .occupationTax
  | .occupationRegistration .. => .occupationRegistration
  | .wagerClass .. => .wagerClass
  | .wagerPrivacy .. => .wagerPrivacy
  | .commencementPayment .. => .commencementPayment
  | .successorLicense .. => .successorLicense

theorem gamingRegime_every_paragraph (x : GamingIssue) :
    coveredRows (gamingRegimePlan x) (gamingRegimeCode x).words ∧
    consequence ⟨gamingRegimeCode x,some true,.gamingRegime x⟩ = .effect (.gamingRegime (decidePlan (gamingRegimePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def sharePremiumCode : GreenmailQuestion → Code
  | .unequalAcquisition .. => .unequalAcquisition

theorem sharePremium_every_paragraph (x : GreenmailQuestion) :
    coveredRows (sharePremiumPlan x) (sharePremiumCode x).words ∧
    consequence ⟨sharePremiumCode x,some true,.sharePremium x⟩ = .effect (.sharePremium (decidePlan (sharePremiumPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assignedDamagesCode : DamagesQuestion → Code
  | .acquiredDamages .. => .acquiredDamages

theorem assignedDamages_every_paragraph (x : DamagesQuestion) :
    coveredRows (assignedDamagesPlan x) (assignedDamagesCode x).words ∧
    consequence ⟨assignedDamagesCode x,some true,.assignedDamages x⟩ = .effect (.assignedDamages (decidePlan (assignedDamagesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def registeredIssuerCode : BondChargeQuestion → Code
  | .unregisteredIssue .. => .unregisteredIssue

theorem registeredIssuer_every_paragraph (x : BondChargeQuestion) :
    coveredRows (registeredIssuerPlan x) (registeredIssuerCode x).words ∧
    consequence ⟨registeredIssuerCode x,some true,.registeredIssuer x⟩ = .effect (.registeredIssuer (decidePlan (registeredIssuerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .charge => interpretationOf library employerFutaCode employerFutaPlan
      .employerFuta .employerFuta employerFuta_every_paragraph (.charge (california940 0))
  | .credit => interpretationOf library employerFutaCode employerFutaPlan
      .employerFuta .employerFuta employerFuta_every_paragraph (.credit ⟨california940 0,none⟩)
  | .experience => interpretationOf library employerFutaCode employerFutaPlan
      .employerFuta .employerFuta employerFuta_every_paragraph (.experience experienceCA)
  | .work => interpretationOf library employerFutaCode employerFutaPlan
      .employerFuta .employerFuta employerFuta_every_paragraph (.work {period := monthlyUI})
  | .deemed => interpretationOf library employerFutaCode employerFutaPlan
      .employerFuta .employerFuta employerFuta_every_paragraph (.deemed monthlyUI)
  | .immunity => interpretationOf library employerFutaCode employerFutaPlan
      .employerFuta .employerFuta employerFuta_every_paragraph (.immunity monthlyUI.services)
  | .citation => interpretationOf library employerFutaCode employerFutaPlan
      .employerFuta .employerFuta employerFuta_every_paragraph (.citation 23)
  | .claim => interpretationOf library stateFundsCode stateFundsPlan
      .stateFunds .stateFunds stateFunds_every_paragraph (.claim certifiedState)
  | .authority => interpretationOf library stateFundsCode stateFundsPlan
      .stateFunds .stateFunds stateFunds_every_paragraph (.authority portState)
  | .otherEmployer => interpretationOf library stateFundsCode stateFundsPlan
      .stateFunds .stateFunds stateFunds_every_paragraph (.otherEmployer (electiveTribe 90))
  | .review => interpretationOf library stateFundsCode stateFundsPlan
      .stateFunds .stateFunds stateFunds_every_paragraph (.review stateChallenge)
  | .employee => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.employee railGratuities)
  | .collection => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.collection railGratuities)
  | .official => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.official (simpleRail true))
  | .unionEarnings => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.unionEarnings (simpleRail true))
  | .carrier => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.carrier railGratuities)
  | .scope => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.scope railGratuities)
  | .compulsion => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.compulsion ⟨true,true,false,true,false⟩)
  | .name => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.name 22)
  | .account => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.account (List.replicate 10 (4,1)))
  | .recovery => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.recovery oldRailTransfer)
  | .coverage => interpretationOf library railLeviesCode railLeviesPlan
      .railLevies .railLevies railLevies_every_paragraph (.coverage oldRailTransfer)
  | .sick => interpretationOf library paidReliefCode paidReliefPlan
      .paidRelief .paidRelief paidRelief_every_paragraph (.sick leaveBenefitExample)
  | .family => interpretationOf library paidReliefCode paidReliefPlan
      .paidRelief .paidRelief paidRelief_every_paragraph (.family leaveBenefitExample)
  | .increase => interpretationOf library paidReliefCode paidReliefPlan
      .paidRelief .paidRelief paidRelief_every_paragraph (.increase leaveBenefitExample)
  | .retention => interpretationOf library paidReliefCode paidReliefPlan
      .paidRelief .paidRelief paidRelief_every_paragraph (.retention (paidReliefExample true))
  | .policy => interpretationOf library healthOffersCode healthOffersPlan
      .healthOffers .healthOffers healthOffers_every_paragraph (.policy (TaxLaw.Insurers.trustFee false false false))
  | .plan => interpretationOf library healthOffersCode healthOffersPlan
      .healthOffers .healthOffers healthOffers_every_paragraph (.plan (TaxLaw.Insurers.trustFee true true false))
  | .exclusion => interpretationOf library healthOffersCode healthOffersPlan
      .healthOffers .healthOffers healthOffers_every_paragraph (.exclusion (TaxLaw.Insurers.trustFee true true true))
  | .offer => interpretationOf library healthOffersCode healthOffersPlan
      .healthOffers .healthOffers healthOffers_every_paragraph (.offer offerExample)
  | .coordination => interpretationOf library healthOffersCode healthOffersPlan
      .healthOffers .healthOffers healthOffers_every_paragraph (.coordination (twoGroupPlans 100))
  | .household => interpretationOf library essentialCareCode essentialCarePlan
      .essentialCare .essentialCare essentialCare_every_paragraph (.household (coverageGapCase 12))
  | .cobra => interpretationOf library continuationTaxCode continuationTaxPlan
      .continuationTax .continuationTax continuationTax_every_paragraph (.cobra spouseCOBRA)
  | .health => interpretationOf library continuationTaxCode continuationTaxPlan
      .continuationTax .continuationTax continuationTax_every_paragraph (.health (issuerFailure true))
  | .pension => interpretationOf library continuationTaxCode continuationTaxPlan
      .continuationTax .continuationTax continuationTax_every_paragraph (.pension reducedPension)
  | .second => interpretationOf library charityReliefCode charityReliefPlan
      .charityRelief .charityRelief charityRelief_every_paragraph (.second courtCase)
  | .first => interpretationOf library charityReliefCode charityReliefPlan
      .charityRelief .charityRelief charityRelief_every_paragraph (.first courtCase)
  | .definition => interpretationOf library charityReliefCode charityReliefPlan
      .charityRelief .charityRelief charityRelief_every_paragraph (.definition courtCase)
  | .investment => interpretationOf library foundationStatusCode foundationStatusPlan
      .foundationStatus .foundationStatus foundationStatus_every_paragraph (.investment endowedFoundation)
  | .parties => interpretationOf library foundationStatusCode foundationStatusPlan
      .foundationStatus .foundationStatus foundationStatus_every_paragraph (.parties (ownerPerson 2001,.selfDeal))
  | .trust => interpretationOf library foundationStatusCode foundationStatusPlan
      .foundationStatus .foundationStatus foundationStatus_every_paragraph (.trust (incomeTrustAt 60))
  | .foreign => interpretationOf library foundationStatusCode foundationStatusPlan
      .foundationStatus .foundationStatus foundationStatus_every_paragraph (.foreign (priorForeignWarning false))
  | .payout => interpretationOf library distributionDutyCode distributionDutyPlan
      .distributionDuty .distributionDuty distributionDuty_every_paragraph (.payout (yearCashExample false))
  | .self => interpretationOf library foundationConductCode foundationConductPlan
      .foundationConduct .foundationConduct foundationConduct_every_paragraph (.self (officialTravelBill 626))
  | .risk => interpretationOf library foundationConductCode foundationConductPlan
      .foundationConduct .foundationConduct foundationConduct_every_paragraph (.risk (assetReinvested true))
  | .expenditure => interpretationOf library foundationConductCode foundationConductPlan
      .foundationConduct .foundationConduct foundationConduct_every_paragraph (.expenditure (politicalGrant false))
  | .campaign => interpretationOf library foundationConductCode foundationConductPlan
      .foundationConduct .foundationConduct foundationConduct_every_paragraph (.campaign (politicalGrant true))
  | .deal => interpretationOf library benefitCoalCode benefitCoalPlan
      .benefitCoal .benefitCoal benefitCoal_every_paragraph (.deal (coalTransfer 1001))
  | .spent => interpretationOf library benefitCoalCode benefitCoalPlan
      .benefitCoal .benefitCoal benefitCoal_every_paragraph (.spent (coalTransfer 1001))
  | .excess => interpretationOf library benefitCoalCode benefitCoalPlan
      .benefitCoal .benefitCoal benefitCoal_every_paragraph (.excess (coalTransfer 1001))
  | .holdings => interpretationOf library restrictedStakeCode restrictedStakePlan
      .restrictedStake .restrictedStake restrictedStake_every_paragraph (.holdings excessiveHolding)
  | .transfer => interpretationOf library charitableAdvisoryCode charitableAdvisoryPlan
      .charitableAdvisory .charitableAdvisory charitableAdvisory_every_paragraph (.transfer (paymentToAdviser true))
  | .distribution => interpretationOf library charitableAdvisoryCode charitableAdvisoryPlan
      .charitableAdvisory .charitableAdvisory charitableAdvisory_every_paragraph (.distribution adviserToPerson)
  | .advice => interpretationOf library charitableAdvisoryCode charitableAdvisoryPlan
      .charitableAdvisory .charitableAdvisory charitableAdvisory_every_paragraph (.advice (paymentToAdviser false))
  | .pay => interpretationOf library campusTaxesCode campusTaxesPlan
      .campusTaxes .campusTaxes campusTaxes_every_paragraph (.pay (coveredRollover 2025))
  | .listed => interpretationOf library campusTaxesCode campusTaxesPlan
      .campusTaxes .campusTaxes campusTaxes_every_paragraph (.listed subsequentListing)
  | .endowment => interpretationOf library campusTaxesCode campusTaxesPlan
      .campusTaxes .campusTaxes campusTaxes_every_paragraph (.endowment (campusThreshold 2025))
  | .electing => interpretationOf library lobbyChargesCode lobbyChargesPlan
      .lobbyCharges .lobbyCharges lobbyCharges_every_paragraph (.electing (combinedLobby true))
  | .nonelected => interpretationOf library lobbyChargesCode lobbyChargesPlan
      .lobbyCharges .lobbyCharges lobbyCharges_every_paragraph (.nonelected (combinedLobby false))
  | .wageCategory => interpretationOf library employmentCoverageCode employmentCoveragePlan
      .employmentCoverage .employmentCoverage employmentCoverage_every_paragraph (.wageCategory beforeAndAfterEmployer)
  | .employerExcess => interpretationOf library employerPlanTaxesCode employerPlanTaxesPlan
      .employerPlanTaxes .employerPlanTaxes employerPlanTaxes_every_paragraph (.employerExcess priorFirst)
  | .welfareDisqualification => interpretationOf library employerPlanTaxesCode employerPlanTaxesPlan
      .employerPlanTaxes .employerPlanTaxes employerPlanTaxes_every_paragraph (.welfareDisqualification (TaxLaw.EmployeePlan.funded true false))
  | .electedFringes => interpretationOf library employerPlanTaxesCode employerPlanTaxesPlan
      .employerPlanTaxes .employerPlanTaxes employerPlanTaxes_every_paragraph (.electedFringes groupDiscounts)
  | .testFailure => interpretationOf library employerPlanTaxesCode employerPlanTaxesPlan
      .employerPlanTaxes .employerPlanTaxes employerPlanTaxes_every_paragraph (.testFailure laterExcessReturn)
  | .excessAccounts => interpretationOf library annualAccountTaxCode annualAccountTaxPlan
      .annualAccountTax .annualAccountTax annualAccountTax_every_paragraph (.excessAccounts hsaExcess)
  | .missedDraws => interpretationOf library annualAccountTaxCode annualAccountTaxPlan
      .annualAccountTax .annualAccountTax annualAccountTax_every_paragraph (.missedDraws (correctedRmd 30))
  | .stockSales => interpretationOf library allocatedSecuritiesCode allocatedSecuritiesPlan
      .allocatedSecurities .allocatedSecurities allocatedSecurities_every_paragraph (.stockSales (saleAndAward 713))
  | .stockAllocations => interpretationOf library allocatedSecuritiesCode allocatedSecuritiesPlan
      .allocatedSecurities .allocatedSecurities allocatedSecurities_every_paragraph (.stockAllocations (saleAndAward 714))
  | .shortage => interpretationOf library pensionAssetTaxCode pensionAssetTaxPlan
      .pensionAssetTax .pensionAssetTax pensionAssetTax_every_paragraph (.shortage criticalShortage)
  | .returnedPlanAssets => interpretationOf library pensionAssetTaxCode pensionAssetTaxPlan
      .pensionAssetTax .pensionAssetTax pensionAssetTax_every_paragraph (.returnedPlanAssets (offsetBenefits 59))
  | .barredDealing => interpretationOf library planDealingCode planDealingPlan
      .planDealing .planDealing planDealing_every_paragraph (.barredDealing (blockPlan 1001))
  | .insuranceFaults => interpretationOf library healthAccountLeviesCode healthAccountLeviesPlan
      .healthAccountLevies .healthAccountLevies healthAccountLevies_every_paragraph (.insuranceFaults failedDenial)
  | .msaParity => interpretationOf library healthAccountLeviesCode healthAccountLeviesPlan
      .healthAccountLevies .healthAccountLevies healthAccountLevies_every_paragraph (.msaParity (TaxLaw.EmployeePlan.accountsCompare false 30))
  | .hsaParity => interpretationOf library healthAccountLeviesCode healthAccountLeviesPlan
      .healthAccountLevies .healthAccountLevies healthAccountLevies_every_paragraph (.hsaParity (TaxLaw.EmployeePlan.accountsCompare true 30))
  | .reitObligation => interpretationOf library fundDistributionsCode fundDistributionsPlan
      .fundDistributions .fundDistributions fundDistributions_every_paragraph (.reitObligation distributionFund)
  | .ricObligation => interpretationOf library fundDistributionsCode fundDistributionsPlan
      .fundDistributions .fundDistributions fundDistributions_every_paragraph (.ricObligation distributionFund)
  | .inversionEquity => interpretationOf library expatriatedEquityCode expatriatedEquityPlan
      .expatriatedEquity .expatriatedEquity expatriatedEquity_every_paragraph (.inversionEquity (newGrant 30))
  | .heavySale => interpretationOf library transportSalesCode transportSalesPlan
      .transportSales .transportSales transportSales_every_paragraph (.heavySale heavyVehicle)
  | .heavySalePrice => interpretationOf library transportSalesCode transportSalesPlan
      .transportSales .transportSales transportSales_every_paragraph (.heavySalePrice heavyVehicle)
  | .heavyDesign => interpretationOf library transportSalesCode transportSalesPlan
      .transportSales .transportSales transportSales_every_paragraph (.heavyDesign {heavyVehicle with specialty := .insulation 35})
  | .guzzlerSales => interpretationOf library transportSalesCode transportSalesPlan
      .transportSales .transportSales transportSales_every_paragraph (.guzzlerSales lastTaxedCar)
  | .tireDispositions => interpretationOf library transportSalesCode transportSalesPlan
      .transportSales .transportSales transportSales_every_paragraph (.tireDispositions (wideTire true))
  | .tireDefinitions => interpretationOf library transportSalesCode transportSalesPlan
      .transportSales .transportSales transportSales_every_paragraph (.tireDefinitions (wideTire false))
  | .roadPayment => interpretationOf library highwayUseTaxCode highwayUseTaxPlan
      .highwayUseTax .highwayUseTax highwayUseTax_every_paragraph (.roadPayment soldTruck)
  | .heavyWeight => interpretationOf library highwayUseTaxCode highwayUseTaxPlan
      .highwayUseTax .highwayUseTax highwayUseTax_every_paragraph (.heavyWeight soldTruck)
  | .mileageRelief => interpretationOf library highwayUseTaxCode highwayUseTaxPlan
      .highwayUseTax .highwayUseTax highwayUseTax_every_paragraph (.mileageRelief limitedRoadUse)
  | .roadProcedure => interpretationOf library highwayUseTaxCode highwayUseTaxPlan
      .highwayUseTax .highwayUseTax highwayUseTax_every_paragraph (.roadProcedure {limitedRoadUse with relief := .tribal7871})
  | .phoneCharge => interpretationOf library communicationsTaxCode communicationsTaxPlan
      .communicationsTax .communicationsTax communicationsTax_every_paragraph (.phoneCharge localPhoneExample)
  | .phoneScope => interpretationOf library communicationsTaxCode communicationsTaxPlan
      .communicationsTax .communicationsTax communicationsTax_every_paragraph (.phoneScope localPhoneExample)
  | .phoneRelief => interpretationOf library communicationsTaxCode communicationsTaxPlan
      .communicationsTax .communicationsTax communicationsTax_every_paragraph (.phoneRelief expiredPhoneCertificate)
  | .phoneSubtotal => interpretationOf library communicationsTaxCode communicationsTaxPlan
      .communicationsTax .communicationsTax communicationsTax_every_paragraph (.phoneSubtotal localPhoneExample)
  | .journeyTax => interpretationOf library airExcisesCode airExcisesPlan
      .airExcises .airExcises airExcises_every_paragraph (.journeyTax offshoreLeg)
  | .taxablePassage => interpretationOf library airExcisesCode airExcisesPlan
      .airExcises .airExcises airExcises_every_paragraph (.taxablePassage offshoreLeg)
  | .carrierCollections => interpretationOf library airExcisesCode airExcisesPlan
      .airExcises .airExcises airExcises_every_paragraph (.carrierCollections offshoreLeg)
  | .cargoPayment => interpretationOf library airExcisesCode airExcisesPlan
      .airExcises .airExcises airExcises_every_paragraph (.cargoPayment offshoreLeg)
  | .cargoScope => interpretationOf library airExcisesCode airExcisesPlan
      .airExcises .airExcises airExcises_every_paragraph (.cargoScope offshoreLeg)
  | .aircraftWeight => interpretationOf library airExcisesCode airExcisesPlan
      .airExcises .airExcises airExcises_every_paragraph (.aircraftWeight awardLight)
  | .groupAircraft => interpretationOf library airExcisesCode airExcisesPlan
      .airExcises .airExcises airExcises_every_paragraph (.groupAircraft offshoreLeg)
  | .harborFee => interpretationOf library harborAndVoyageCode harborAndVoyagePlan
      .harborAndVoyage .harborAndVoyage harborAndVoyage_every_paragraph (.harborFee cargoExample)
  | .coveredPort => interpretationOf library harborAndVoyageCode harborAndVoyagePlan
      .harborAndVoyage .harborAndVoyage harborAndVoyage_every_paragraph (.coveredPort cargoExample)
  | .cruiseFare => interpretationOf library harborAndVoyageCode harborAndVoyagePlan
      .harborAndVoyage .harborAndVoyage harborAndVoyage_every_paragraph (.cruiseFare (sailHours 720))
  | .voyageClass => interpretationOf library harborAndVoyageCode harborAndVoyagePlan
      .harborAndVoyage .harborAndVoyage harborAndVoyage_every_paragraph (.voyageClass (sailHours 719))
  | .remittedFunds => interpretationOf library remittanceTaxCode remittanceTaxPlan
      .remittanceTax .remittanceTax remittanceTax_every_paragraph (.remittedFunds (examplePayment 2025))
  | .purchases4501 => interpretationOf library repurchaseDutyCode repurchaseDutyPlan
      .repurchaseDuty .repurchaseDuty repurchaseDuty_every_paragraph (.purchases4501 foreignShareBuyer)
  | .insurancePaper => interpretationOf library policyDutyCode policyDutyPlan
      .policyDuty .policyDuty policyDuty_every_paragraph (.insurancePaper federalPolicy)
  | .foreignPolicyRole => interpretationOf library policyDutyCode policyDutyPlan
      .policyDuty .policyDuty policyDuty_every_paragraph (.foreignPolicyRole federalPolicy)
  | .ignoredInsurance => interpretationOf library policyDutyCode policyDutyPlan
      .policyDuty .policyDuty policyDuty_every_paragraph (.ignoredInsurance federalPolicy)
  | .wagerBase => interpretationOf library gamingRegimeCode gamingRegimePlan
      .gamingRegime .gamingRegime gamingRegime_every_paragraph (.wagerBase (newBookmaker true))
  | .wagerExempt => interpretationOf library gamingRegimeCode gamingRegimePlan
      .gamingRegime .gamingRegime gamingRegime_every_paragraph (.wagerExempt (newBookmaker true))
  | .wagerLocation => interpretationOf library gamingRegimeCode gamingRegimePlan
      .gamingRegime .gamingRegime gamingRegime_every_paragraph (.wagerLocation (newBookmaker true))
  | .occupationTax => interpretationOf library gamingRegimeCode gamingRegimePlan
      .gamingRegime .gamingRegime gamingRegime_every_paragraph (.occupationTax (newBookmaker true))
  | .occupationRegistration => interpretationOf library gamingRegimeCode gamingRegimePlan
      .gamingRegime .gamingRegime gamingRegime_every_paragraph (.occupationRegistration (newBookmaker true))
  | .wagerClass => interpretationOf library gamingRegimeCode gamingRegimePlan
      .gamingRegime .gamingRegime gamingRegime_every_paragraph (.wagerClass (newBookmaker true))
  | .wagerPrivacy => interpretationOf library gamingRegimeCode gamingRegimePlan
      .gamingRegime .gamingRegime gamingRegime_every_paragraph (.wagerPrivacy (newBookmaker true))
  | .commencementPayment => interpretationOf library gamingRegimeCode gamingRegimePlan
      .gamingRegime .gamingRegime gamingRegime_every_paragraph (.commencementPayment (newBookmaker true))
  | .successorLicense => interpretationOf library gamingRegimeCode gamingRegimePlan
      .gamingRegime .gamingRegime gamingRegime_every_paragraph (.successorLicense (newBookmaker true))
  | .unequalAcquisition => interpretationOf library sharePremiumCode sharePremiumPlan
      .sharePremium .sharePremium sharePremium_every_paragraph (.unequalAcquisition (TaxLaw.SpecialTransfers.purchased false true).transaction)
  | .acquiredDamages => interpretationOf library assignedDamagesCode assignedDamagesPlan
      .assignedDamages .assignedDamages assignedDamages_every_paragraph (.acquiredDamages (TaxLaw.SpecialTransfers.acquiredRights false false))
  | .unregisteredIssue => interpretationOf library registeredIssuerCode registeredIssuerPlan
      .registeredIssuer .registeredIssuer registeredIssuer_every_paragraph (.unregisteredIssue (bondDays 1))

def catalog : List Code := [
  .charge, .credit, .experience, .work, .deemed,
  .immunity, .citation, .claim, .authority, .otherEmployer,
  .review, .employee, .collection, .official, .unionEarnings,
  .carrier, .scope, .compulsion, .name, .account,
  .recovery, .coverage, .sick, .family, .increase,
  .retention, .policy, .plan, .exclusion, .offer,
  .coordination, .household, .cobra, .health, .pension,
  .second, .first, .definition, .investment, .parties,
  .trust, .foreign, .payout, .self, .risk,
  .expenditure, .campaign, .deal, .spent, .excess,
  .holdings, .transfer, .distribution, .advice, .pay,
  .listed, .endowment, .electing, .nonelected, .wageCategory,
  .employerExcess, .welfareDisqualification, .electedFringes, .testFailure, .excessAccounts,
  .missedDraws, .stockSales, .stockAllocations, .shortage, .returnedPlanAssets,
  .barredDealing, .insuranceFaults, .msaParity, .hsaParity, .reitObligation,
  .ricObligation, .inversionEquity, .heavySale, .heavySalePrice, .heavyDesign,
  .guzzlerSales, .tireDispositions, .tireDefinitions, .roadPayment, .heavyWeight,
  .mileageRelief, .roadProcedure, .phoneCharge, .phoneScope, .phoneRelief,
  .phoneSubtotal, .journeyTax, .taxablePassage, .carrierCollections, .cargoPayment,
  .cargoScope, .aircraftWeight, .groupAircraft, .harborFee, .coveredPort,
  .cruiseFare, .voyageClass, .remittedFunds, .purchases4501, .insurancePaper,
  .foreignPolicyRole, .ignoredInsurance, .wagerBase, .wagerExempt, .wagerLocation,
  .occupationTax, .occupationRegistration, .wagerClass, .wagerPrivacy, .commencementPayment,
  .successorLicense, .unequalAcquisition, .acquiredDamages, .unregisteredIssue]
end TaxLaw.BusinessCreditsEmployerFutaLaw
