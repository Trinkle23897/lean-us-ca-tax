import TaxLaw.BusinessCreditsWineCharacteristicsRules
namespace TaxLaw.BusinessCreditsWineCharacteristicsLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def wineCharacteristicsCode : WineCharacteristicsQuestion → Code
  | .naturalCellar .. => .naturalCellar
  | .grapeLimits .. => .grapeLimits
  | .berryLimits .. => .berryLimits
  | .extraSweet .. => .extraSweet
  | .specialFormula .. => .specialFormula
  | .farmWine .. => .farmWine
  | .geographicName .. => .geographicName
  | .wineTerminology .. => .wineTerminology

theorem wineCharacteristics_every_paragraph (x : WineCharacteristicsQuestion) :
    coveredRows (wineCharacteristicsPlan x) (wineCharacteristicsCode x).words ∧
    consequence ⟨wineCharacteristicsCode x,some true,.wineCharacteristics x⟩ = .effect (.wineCharacteristics (decidePlan (wineCharacteristicsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def alcoholSanctionsCode : AlcoholSanctionsQuestion → Code
  | .spiritsOffenses .. => .spiritsOffenses
  | .documentOffenses .. => .documentOffenses
  | .containerOffenses .. => .containerOffenses
  | .denaturedOffenses .. => .denaturedOffenses
  | .drawbackOffenses .. => .drawbackOffenses
  | .seizedGoods .. => .seizedGoods
  | .taxpaidRemaining .. => .taxpaidRemaining
  | .improperPackage .. => .improperPackage
  | .propertyForfeiture .. => .propertyForfeiture
  | .wineOffenses .. => .wineOffenses
  | .beerOffenses .. => .beerOffenses
  | .signOffenses .. => .signOffenses
  | .spiritsArrears .. => .spiritsArrears
  | .liquorAggravation .. => .liquorAggravation
  | .liquorProperty .. => .liquorProperty
  | .liquorDisposal .. => .liquorDisposal

theorem alcoholSanctions_every_paragraph (x : AlcoholSanctionsQuestion) :
    coveredRows (alcoholSanctionsPlan x) (alcoholSanctionsCode x).words ∧
    consequence ⟨alcoholSanctionsCode x,some true,.alcoholSanctions x⟩ = .effect (.alcoholSanctions (decidePlan (alcoholSanctionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def tobaccoArticlesCode : TobaccoArticlesQuestion → Code
  | .tobaccoRates .. => .tobaccoRates
  | .tobaccoScope .. => .tobaccoScope
  | .tobaccoCollection .. => .tobaccoCollection
  | .tobaccoRelease .. => .tobaccoRelease
  | .tobaccoLoss .. => .tobaccoLoss

theorem tobaccoArticles_every_paragraph (x : TobaccoArticlesQuestion) :
    coveredRows (tobaccoArticlesPlan x) (tobaccoArticlesCode x).words ∧
    consequence ⟨tobaccoArticlesCode x,some true,.tobaccoArticles x⟩ = .effect (.tobaccoArticles (decidePlan (tobaccoArticlesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def tobaccoRegulationCode : TobaccoRegulationQuestion → Code
  | .tobaccoBond .. => .tobaccoBond
  | .tobaccoApplicant .. => .tobaccoApplicant
  | .tobaccoPermit .. => .tobaccoPermit
  | .tobaccoLabels .. => .tobaccoLabels
  | .tobaccoSiteTax .. => .tobaccoSiteTax
  | .tobaccoSpecialPayment .. => .tobaccoSpecialPayment
  | .tobaccoSpecialPlaces .. => .tobaccoSpecialPlaces
  | .removedTobacco .. => .removedTobacco
  | .exportTobacco .. => .exportTobacco
  | .tobaccoAssessment .. => .tobaccoAssessment
  | .tobaccoProceeding .. => .tobaccoProceeding
  | .seizedTobacco .. => .seizedTobacco

theorem tobaccoRegulation_every_paragraph (x : TobaccoRegulationQuestion) :
    coveredRows (tobaccoRegulationPlan x) (tobaccoRegulationCode x).words ∧
    consequence ⟨tobaccoRegulationCode x,some true,.tobaccoRegulation x⟩ = .effect (.tobaccoRegulation (decidePlan (tobaccoRegulationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def chapter53AdministrationCode : Chapter53AdministrationQuestion → Code
  | .chapter53Occupation .. => .chapter53Occupation
  | .chapter53TransferTax .. => .chapter53TransferTax
  | .chapter53Approval .. => .chapter53Approval
  | .chapter53MakingTax .. => .chapter53MakingTax
  | .chapter53Registry .. => .chapter53Registry
  | .chapter53Identity .. => .chapter53Identity
  | .chapter53Import .. => .chapter53Import
  | .chapter53Scope .. => .chapter53Scope
  | .chapter53Evidence .. => .chapter53Evidence
  | .chapter53BusinessExemption .. => .chapter53BusinessExemption
  | .chapter53EventExemption .. => .chapter53EventExemption
  | .chapter53LocalAgency .. => .chapter53LocalAgency
  | .chapter53Violation .. => .chapter53Violation
  | .chapter53Forfeiture .. => .chapter53Forfeiture

theorem chapter53Administration_every_paragraph (x : Chapter53AdministrationQuestion) :
    coveredRows (chapter53AdministrationPlan x) (chapter53AdministrationCode x).words ∧
    consequence ⟨chapter53AdministrationCode x,some true,.chapter53Administration x⟩ = .effect (.chapter53Administration (decidePlan (chapter53AdministrationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def professionalAssessmentsCode : ProfessionalAssessmentsQuestion → Code
  | .preparedPosition .. => .preparedPosition
  | .preparerFailure .. => .preparerFailure
  | .preparerLimit .. => .preparerLimit
  | .promotionClaim .. => .promotionClaim
  | .aidedReturn .. => .aidedReturn
  | .unfoundedReturn .. => .unfoundedReturn
  | .promoterSuit .. => .promoterSuit
  | .preparerDisclosure .. => .preparerDisclosure
  | .assessmentConsent .. => .assessmentConsent
  | .errantAppraisal .. => .errantAppraisal
  | .energyCertification .. => .energyCertification

theorem professionalAssessments_every_paragraph (x : ProfessionalAssessmentsQuestion) :
    coveredRows (professionalAssessmentsPlan x) (professionalAssessmentsCode x).words ∧
    consequence ⟨professionalAssessmentsCode x,some true,.professionalAssessments x⟩ = .effect (.professionalAssessments (decidePlan (professionalAssessmentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def civilChargesCode : CivilChargesQuestion → Code
  | .stampCharge .. => .stampCharge
  | .insolventPenalty .. => .insolventPenalty
  | .invalidChildElection .. => .invalidChildElection
  | .assessableCivil .. => .assessableCivil
  | .civilCourtCharge .. => .civilCourtCharge
  | .incorrectRefund .. => .incorrectRefund
  | .foreignTrustPenalty .. => .foreignTrustPenalty
  | .foreignExchangeFailure .. => .foreignExchangeFailure
  | .unsupportedCertificate .. => .unsupportedCertificate
  | .foundationRepeat .. => .foundationRepeat
  | .foreignCreditChange .. => .foreignCreditChange
  | .taxFavoredReports .. => .taxFavoredReports
  | .planRecordCharge .. => .planRecordCharge
  | .brokerStatementCharge .. => .brokerStatementCharge
  | .oidReportingCharge .. => .oidReportingCharge
  | .politicalRequestCharge .. => .politicalRequestCharge
  | .governmentServiceOffer .. => .governmentServiceOffer
  | .undisclosedTreaty .. => .undisclosedTreaty
  | .contributionNoticePenalty .. => .contributionNoticePenalty
  | .donatedVehicleStatement .. => .donatedVehicleStatement
  | .assistanceNoticeFailure .. => .assistanceNoticeFailure

theorem civilCharges_every_paragraph (x : CivilChargesQuestion) :
    coveredRows (civilChargesPlan x) (civilChargesCode x).words ∧
    consequence ⟨civilChargesCode x,some true,.civilCharges x⟩ = .effect (.civilCharges (decidePlan (civilChargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def annualStatementsCode : AnnualStatementsQuestion → Code
  | .incorrectAgencyReturn .. => .incorrectAgencyReturn
  | .incorrectStatement .. => .incorrectStatement
  | .statementCategories .. => .statementCategories

theorem annualStatements_every_paragraph (x : AnnualStatementsQuestion) :
    coveredRows (annualStatementsPlan x) (annualStatementsCode x).words ∧
    consequence ⟨annualStatementsCode x,some true,.annualStatements x⟩ = .effect (.annualStatements (decidePlan (annualStatementsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fuelAssessmentCode : FuelAssessmentQuestion → Code
  | .dyedTaxCharge .. => .dyedTaxCharge
  | .inspectionRefusal .. => .inspectionRefusal
  | .displayFailures .. => .displayFailures
  | .registrationDays .. => .registrationDays
  | .facilityReporting .. => .facilityReporting
  | .systemPenalty .. => .systemPenalty
  | .fuelCompliance .. => .fuelCompliance

theorem fuelAssessment_every_paragraph (x : FuelAssessmentQuestion) :
    coveredRows (fuelAssessmentPlan x) (fuelAssessmentCode x).words ∧
    consequence ⟨fuelAssessmentCode x,some true,.fuelAssessment x⟩ = .effect (.fuelAssessment (decidePlan (fuelAssessmentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def missingNoticesCode : MissingNoticesQuestion → Code
  | .unfiledDeclarations .. => .unfiledDeclarations

theorem missingNotices_every_paragraph (x : MissingNoticesQuestion) :
    coveredRows (missingNoticesPlan x) (missingNoticesCode x).words ∧
    consequence ⟨missingNoticesCode x,some true,.missingNotices x⟩ = .effect (.missingNotices (decidePlan (missingNoticesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def zoneReportsCode : ZoneReportsQuestion → Code
  | .zonePenalty .. => .zonePenalty
  | .zoneFundReturn .. => .zoneFundReturn
  | .zoneBusinessStatement .. => .zoneBusinessStatement

theorem zoneReports_every_paragraph (x : ZoneReportsQuestion) :
    coveredRows (zoneReportsPlan x) (zoneReportsCode x).words ∧
    consequence ⟨zoneReportsCode x,some true,.zoneReports x⟩ = .effect (.zoneReports (decidePlan (zoneReportsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def delinquentReturnsCode : DelinquentReturnsQuestion → Code
  | .returnAdditions .. => .returnAdditions

theorem delinquentReturns_every_paragraph (x : DelinquentReturnsQuestion) :
    coveredRows (delinquentReturnsPlan x) (delinquentReturnsCode x).words ∧
    consequence ⟨delinquentReturnsCode x,some true,.delinquentReturns x⟩ = .effect (.delinquentReturns (decidePlan (delinquentReturnsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def depositSanctionsCode : DepositSanctionsQuestion → Code
  | .requiredDeposits .. => .requiredDeposits
  | .responsibleCharge .. => .responsibleCharge

theorem depositSanctions_every_paragraph (x : DepositSanctionsQuestion) :
    coveredRows (depositSanctionsPlan x) (depositSanctionsCode x).words ∧
    consequence ⟨depositSanctionsCode x,some true,.depositSanctions x⟩ = .effect (.depositSanctions (decidePlan (depositSanctionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def statutoryInterestCode : StatutoryInterestQuestion → Code
  | .underpaymentClock .. => .underpaymentClock
  | .overpaymentClock .. => .overpaymentClock
  | .interestReferences .. => .interestReferences
  | .quarterlyRates .. => .quarterlyRates
  | .dailyCompounding .. => .dailyCompounding

theorem statutoryInterest_every_paragraph (x : StatutoryInterestQuestion) :
    coveredRows (statutoryInterestPlan x) (statutoryInterestCode x).words ∧
    consequence ⟨statutoryInterestCode x,some true,.statutoryInterest x⟩ = .effect (.statutoryInterest (decidePlan (statutoryInterestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def depositInterestCode : DepositInterestQuestion → Code
  | .cashTaxReserve .. => .cashTaxReserve

theorem depositInterest_every_paragraph (x : DepositInterestQuestion) :
    coveredRows (depositInterestPlan x) (depositInterestCode x).words ∧
    consequence ⟨depositInterestCode x,some true,.depositInterest x⟩ = .effect (.depositInterest (decidePlan (depositInterestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def assessmentClocksCode : AssessmentClocksQuestion → Code
  | .yearsToAssess .. => .yearsToAssess
  | .levyAfterAssessment .. => .levyAfterAssessment
  | .collectionTolling .. => .collectionTolling
  | .assessmentCrossSections .. => .assessmentCrossSections

theorem assessmentClocks_every_paragraph (x : AssessmentClocksQuestion) :
    coveredRows (assessmentClocksPlan x) (assessmentClocksCode x).words ∧
    consequence ⟨assessmentClocksCode x,some true,.assessmentClocks x⟩ = .effect (.assessmentClocks (decidePlan (assessmentClocksPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def refundLimitationsCode : RefundLimitationsQuestion → Code
  | .refundLimitUS .. => .refundLimitUS
  | .adjudicatedRefund .. => .adjudicatedRefund
  | .deemedReceipt .. => .deemedReceipt
  | .refundReferences .. => .refundReferences

theorem refundLimitations_every_paragraph (x : RefundLimitationsQuestion) :
    coveredRows (refundLimitationsPlan x) (refundLimitationsCode x).words ∧
    consequence ⟨refundLimitationsCode x,some true,.refundLimitations x⟩ = .effect (.refundLimitations (decidePlan (refundLimitationsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .naturalCellar => interpretationOf library wineCharacteristicsCode wineCharacteristicsPlan
      .wineCharacteristics .wineCharacteristics wineCharacteristics_every_paragraph (.naturalCellar priorWineLabel)
  | .grapeLimits => interpretationOf library wineCharacteristicsCode wineCharacteristicsPlan
      .wineCharacteristics .wineCharacteristics wineCharacteristics_every_paragraph (.grapeLimits priorWineLabel)
  | .berryLimits => interpretationOf library wineCharacteristicsCode wineCharacteristicsPlan
      .wineCharacteristics .wineCharacteristics wineCharacteristics_every_paragraph (.berryLimits priorWineLabel)
  | .extraSweet => interpretationOf library wineCharacteristicsCode wineCharacteristicsPlan
      .wineCharacteristics .wineCharacteristics wineCharacteristics_every_paragraph (.extraSweet priorWineLabel)
  | .specialFormula => interpretationOf library wineCharacteristicsCode wineCharacteristicsPlan
      .wineCharacteristics .wineCharacteristics wineCharacteristics_every_paragraph (.specialFormula priorWineLabel)
  | .farmWine => interpretationOf library wineCharacteristicsCode wineCharacteristicsPlan
      .wineCharacteristics .wineCharacteristics wineCharacteristics_every_paragraph (.farmWine priorWineLabel)
  | .geographicName => interpretationOf library wineCharacteristicsCode wineCharacteristicsPlan
      .wineCharacteristics .wineCharacteristics wineCharacteristics_every_paragraph (.geographicName priorWineLabel)
  | .wineTerminology => interpretationOf library wineCharacteristicsCode wineCharacteristicsPlan
      .wineCharacteristics .wineCharacteristics wineCharacteristics_every_paragraph (.wineTerminology priorWineLabel)
  | .spiritsOffenses => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.spiritsOffenses ({ alcoholFinding with charge := .operations }))
  | .documentOffenses => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.documentOffenses ({ alcoholFinding with charge := .records }))
  | .containerOffenses => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.containerOffenses ({ alcoholFinding with charge := .marks }))
  | .denaturedOffenses => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.denaturedOffenses ({ alcoholFinding with charge := .denatured }))
  | .drawbackOffenses => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.drawbackOffenses alcoholFinding)
  | .seizedGoods => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.seizedGoods seizureFinding)
  | .taxpaidRemaining => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.taxpaidRemaining seizureFinding)
  | .improperPackage => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.improperPackage seizureFinding)
  | .propertyForfeiture => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.propertyForfeiture ({ alcoholFinding with charge := .operations }))
  | .wineOffenses => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.wineOffenses ({ alcoholFinding with charge := .wine }))
  | .beerOffenses => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.beerOffenses ({ alcoholFinding with charge := .beerMaking }))
  | .signOffenses => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.signOffenses ({ alcoholFinding with charge := .falseSign }))
  | .spiritsArrears => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.spiritsArrears alcoholFinding)
  | .liquorAggravation => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.liquorAggravation ({ alcoholFinding with charge := .findingA5685 }))
  | .liquorProperty => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.liquorProperty ({ alcoholFinding with charge := .possession }))
  | .liquorDisposal => interpretationOf library alcoholSanctionsCode alcoholSanctionsPlan
      .alcoholSanctions .alcoholSanctions alcoholSanctions_every_paragraph (.liquorDisposal seizureFinding)
  | .tobaccoRates => interpretationOf library tobaccoArticlesCode tobaccoArticlesPlan
      .tobaccoArticles .tobaccoArticles tobaccoArticles_every_paragraph (.tobaccoRates soldTobacco)
  | .tobaccoScope => interpretationOf library tobaccoArticlesCode tobaccoArticlesPlan
      .tobaccoArticles .tobaccoArticles tobaccoArticles_every_paragraph (.tobaccoScope soldTobacco)
  | .tobaccoCollection => interpretationOf library tobaccoArticlesCode tobaccoArticlesPlan
      .tobaccoArticles .tobaccoArticles tobaccoArticles_every_paragraph (.tobaccoCollection soldTobacco)
  | .tobaccoRelease => interpretationOf library tobaccoArticlesCode tobaccoArticlesPlan
      .tobaccoArticles .tobaccoArticles tobaccoArticles_every_paragraph (.tobaccoRelease bondedTobacco)
  | .tobaccoLoss => interpretationOf library tobaccoArticlesCode tobaccoArticlesPlan
      .tobaccoArticles .tobaccoArticles tobaccoArticles_every_paragraph (.tobaccoLoss tobaccoClaim)
  | .tobaccoBond => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.tobaccoBond tobaccoLicense)
  | .tobaccoApplicant => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.tobaccoApplicant tobaccoLicense)
  | .tobaccoPermit => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.tobaccoPermit tobaccoLicense)
  | .tobaccoLabels => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.tobaccoLabels tobaccoLicense)
  | .tobaccoSiteTax => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.tobaccoSiteTax tobaccoLicense)
  | .tobaccoSpecialPayment => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.tobaccoSpecialPayment tobaccoLicense)
  | .tobaccoSpecialPlaces => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.tobaccoSpecialPlaces tobaccoLicense)
  | .removedTobacco => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.removedTobacco tobaccoEnforcement)
  | .exportTobacco => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.exportTobacco tobaccoEnforcement)
  | .tobaccoAssessment => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.tobaccoAssessment tobaccoEnforcement)
  | .tobaccoProceeding => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.tobaccoProceeding tobaccoEnforcement)
  | .seizedTobacco => interpretationOf library tobaccoRegulationCode tobaccoRegulationPlan
      .tobaccoRegulation .tobaccoRegulation tobaccoRegulation_every_paragraph (.seizedTobacco tobaccoEnforcement)
  | .chapter53Occupation => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53Occupation chapter53Sample)
  | .chapter53TransferTax => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53TransferTax chapter53Sample)
  | .chapter53Approval => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53Approval chapter53Sample)
  | .chapter53MakingTax => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53MakingTax chapter53Maker)
  | .chapter53Registry => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53Registry chapter53Sample)
  | .chapter53Identity => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53Identity chapter53Sample)
  | .chapter53Import => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53Import chapter53Sample)
  | .chapter53Scope => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53Scope chapter53Sample)
  | .chapter53Evidence => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53Evidence chapter53Sample)
  | .chapter53BusinessExemption => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53BusinessExemption chapter53Sample)
  | .chapter53EventExemption => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53EventExemption chapter53Sample)
  | .chapter53LocalAgency => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53LocalAgency chapter53Sample)
  | .chapter53Violation => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53Violation chapter53Sample)
  | .chapter53Forfeiture => interpretationOf library chapter53AdministrationCode chapter53AdministrationPlan
      .chapter53Administration .chapter53Administration chapter53Administration_every_paragraph (.chapter53Forfeiture chapter53Sample)
  | .preparedPosition => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.preparedPosition ordinaryFiling)
  | .preparerFailure => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.preparerFailure ordinaryFiling)
  | .preparerLimit => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.preparerLimit ordinaryFiling)
  | .promotionClaim => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.promotionClaim ordinaryFiling)
  | .aidedReturn => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.aidedReturn assistedFiling)
  | .unfoundedReturn => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.unfoundedReturn ordinaryFiling)
  | .promoterSuit => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.promoterSuit assistedFiling)
  | .preparerDisclosure => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.preparerDisclosure ordinaryFiling)
  | .assessmentConsent => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.assessmentConsent ordinaryFiling)
  | .errantAppraisal => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.errantAppraisal ordinaryFiling)
  | .energyCertification => interpretationOf library professionalAssessmentsCode professionalAssessmentsPlan
      .professionalAssessments .professionalAssessments professionalAssessments_every_paragraph (.energyCertification laterCertification)
  | .stampCharge => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.stampCharge ⟨true,false,1345⟩)
  | .insolventPenalty => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.insolventPenalty bankruptcyRecord)
  | .invalidChildElection => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.invalidChildElection ⟨2026,true,true,false⟩)
  | .assessableCivil => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.assessableCivil ⟨false,true,true,500⟩)
  | .civilCourtCharge => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.civilCourtCharge ⟨true,false,false,true,false,true,true,false,false,300⟩)
  | .incorrectRefund => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.incorrectRefund payrollClaim)
  | .foreignTrustPenalty => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.foreignTrustPenalty lateTrustReturn)
  | .foreignExchangeFailure => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.foreignExchangeFailure (⟨true,true,true,some 241⟩))
  | .unsupportedCertificate => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.unsupportedCertificate ⟨true,false,5000,100,4900,200⟩)
  | .foundationRepeat => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.foundationRepeat ⟨false,false,true,true,950⟩)
  | .foreignCreditChange => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.foreignCreditChange ⟨true,false,6,150⟩)
  | .taxFavoredReports => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.taxFavoredReports ⟨2025,1,1,1,0,3,5,.ira,false,false⟩)
  | .planRecordCharge => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.planRecordCharge ⟨1200,false,false,false,false⟩)
  | .brokerStatementCharge => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.brokerStatementCharge ⟨true,true,false,2⟩)
  | .oidReportingCharge => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.oidReportingCharge (⟨27,some 5600000⟩))
  | .politicalRequestCharge => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.politicalRequestCharge ⟨13,[4900],.mail⟩)
  | .governmentServiceOffer => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.governmentServiceOffer ⟨true,false,true,true,[1600,2001]⟩)
  | .undisclosedTreaty => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.undisclosedTreaty ⟨2,1000,true,true⟩)
  | .contributionNoticePenalty => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.contributionNoticePenalty ⟨510,false⟩)
  | .donatedVehicleStatement => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.donatedVehicleStatement ⟨true,true,8800,3000⟩)
  | .assistanceNoticeFailure => interpretationOf library civilChargesCode civilChargesPlan
      .civilCharges .civilCharges civilCharges_every_paragraph (.assistanceNoticeFailure ⟨true,true,600⟩)
  | .incorrectAgencyReturn => interpretationOf library annualStatementsCode annualStatementsPlan
      .annualStatements .annualStatements annualStatements_every_paragraph (.incorrectAgencyReturn reportingExample)
  | .incorrectStatement => interpretationOf library annualStatementsCode annualStatementsPlan
      .annualStatements .annualStatements annualStatements_every_paragraph (.incorrectStatement reportingExample)
  | .statementCategories => interpretationOf library annualStatementsCode annualStatementsPlan
      .annualStatements .annualStatements annualStatements_every_paragraph (.statementCategories reportingExample)
  | .dyedTaxCharge => interpretationOf library fuelAssessmentCode fuelAssessmentPlan
      .fuelAssessment .fuelAssessment fuelAssessment_every_paragraph (.dyedTaxCharge displayRepeat)
  | .inspectionRefusal => interpretationOf library fuelAssessmentCode fuelAssessmentPlan
      .fuelAssessment .fuelAssessment fuelAssessment_every_paragraph (.inspectionRefusal displayRepeat)
  | .displayFailures => interpretationOf library fuelAssessmentCode fuelAssessmentPlan
      .fuelAssessment .fuelAssessment fuelAssessment_every_paragraph (.displayFailures displayRepeat)
  | .registrationDays => interpretationOf library fuelAssessmentCode fuelAssessmentPlan
      .fuelAssessment .fuelAssessment fuelAssessment_every_paragraph (.registrationDays displayRepeat)
  | .facilityReporting => interpretationOf library fuelAssessmentCode fuelAssessmentPlan
      .fuelAssessment .fuelAssessment fuelAssessment_every_paragraph (.facilityReporting displayRepeat)
  | .systemPenalty => interpretationOf library fuelAssessmentCode fuelAssessmentPlan
      .fuelAssessment .fuelAssessment fuelAssessment_every_paragraph (.systemPenalty displayRepeat)
  | .fuelCompliance => interpretationOf library fuelAssessmentCode fuelAssessmentPlan
      .fuelAssessment .fuelAssessment fuelAssessment_every_paragraph (.fuelCompliance displayRepeat)
  | .unfiledDeclarations => interpretationOf library missingNoticesCode missingNoticesPlan
      .missingNotices .missingNotices missingNotices_every_paragraph (.unfiledDeclarations splitTrustReturn)
  | .zonePenalty => interpretationOf library zoneReportsCode zoneReportsPlan
      .zoneReports .zoneReports zoneReports_every_paragraph (.zonePenalty fundFirstYear)
  | .zoneFundReturn => interpretationOf library zoneReportsCode zoneReportsPlan
      .zoneReports .zoneReports zoneReports_every_paragraph (.zoneFundReturn fundFirstYear)
  | .zoneBusinessStatement => interpretationOf library zoneReportsCode zoneReportsPlan
      .zoneReports .zoneReports zoneReports_every_paragraph (.zoneBusinessStatement fundFirstYear)
  | .returnAdditions => interpretationOf library delinquentReturnsCode delinquentReturnsPlan
      .delinquentReturns .delinquentReturns delinquentReturns_every_paragraph (.returnAdditions partialBalance)
  | .requiredDeposits => interpretationOf library depositSanctionsCode depositSanctionsPlan
      .depositSanctions .depositSanctions depositSanctions_every_paragraph (.requiredDeposits securedPayment)
  | .responsibleCharge => interpretationOf library depositSanctionsCode depositSanctionsPlan
      .depositSanctions .depositSanctions depositSanctions_every_paragraph (.responsibleCharge securedPayment)
  | .underpaymentClock => interpretationOf library statutoryInterestCode statutoryInterestPlan
      .statutoryInterest .statutoryInterest statutoryInterest_every_paragraph (.underpaymentClock taxInterestIssue)
  | .overpaymentClock => interpretationOf library statutoryInterestCode statutoryInterestPlan
      .statutoryInterest .statutoryInterest statutoryInterest_every_paragraph (.overpaymentClock corporateTierRefund)
  | .interestReferences => interpretationOf library statutoryInterestCode statutoryInterestPlan
      .statutoryInterest .statutoryInterest statutoryInterest_every_paragraph (.interestReferences corporateTierRefund)
  | .quarterlyRates => interpretationOf library statutoryInterestCode statutoryInterestPlan
      .statutoryInterest .statutoryInterest statutoryInterest_every_paragraph (.quarterlyRates taxInterestIssue)
  | .dailyCompounding => interpretationOf library statutoryInterestCode statutoryInterestPlan
      .statutoryInterest .statutoryInterest statutoryInterest_every_paragraph (.dailyCompounding taxInterestIssue)
  | .cashTaxReserve => interpretationOf library depositInterestCode depositInterestPlan
      .depositInterest .depositInterest depositInterest_every_paragraph (.cashTaxReserve reservedTax)
  | .yearsToAssess => interpretationOf library assessmentClocksCode assessmentClocksPlan
      .assessmentClocks .assessmentClocks assessmentClocks_every_paragraph (.yearsToAssess limitedAssessment)
  | .levyAfterAssessment => interpretationOf library assessmentClocksCode assessmentClocksPlan
      .assessmentClocks .assessmentClocks assessmentClocks_every_paragraph (.levyAfterAssessment limitedAssessment)
  | .collectionTolling => interpretationOf library assessmentClocksCode assessmentClocksPlan
      .assessmentClocks .assessmentClocks assessmentClocks_every_paragraph (.collectionTolling limitedAssessment)
  | .assessmentCrossSections => interpretationOf library assessmentClocksCode assessmentClocksPlan
      .assessmentClocks .assessmentClocks assessmentClocks_every_paragraph (.assessmentCrossSections limitedAssessment)
  | .refundLimitUS => interpretationOf library refundLimitationsCode refundLimitationsPlan
      .refundLimitations .refundLimitations refundLimitations_every_paragraph (.refundLimitUS timelyLostDollars)
  | .adjudicatedRefund => interpretationOf library refundLimitationsCode refundLimitationsPlan
      .refundLimitations .refundLimitations refundLimitations_every_paragraph (.adjudicatedRefund timelyLostDollars)
  | .deemedReceipt => interpretationOf library refundLimitationsCode refundLimitationsPlan
      .refundLimitations .refundLimitations refundLimitations_every_paragraph (.deemedReceipt timelyLostDollars)
  | .refundReferences => interpretationOf library refundLimitationsCode refundLimitationsPlan
      .refundLimitations .refundLimitations refundLimitations_every_paragraph (.refundReferences timelyLostDollars)

def catalog : List Code := [
  .naturalCellar, .grapeLimits, .berryLimits, .extraSweet, .specialFormula,
  .farmWine, .geographicName, .wineTerminology, .spiritsOffenses, .documentOffenses,
  .containerOffenses, .denaturedOffenses, .drawbackOffenses, .seizedGoods, .taxpaidRemaining,
  .improperPackage, .propertyForfeiture, .wineOffenses, .beerOffenses, .signOffenses,
  .spiritsArrears, .liquorAggravation, .liquorProperty, .liquorDisposal, .tobaccoRates,
  .tobaccoScope, .tobaccoCollection, .tobaccoRelease, .tobaccoLoss, .tobaccoBond,
  .tobaccoApplicant, .tobaccoPermit, .tobaccoLabels, .tobaccoSiteTax, .tobaccoSpecialPayment,
  .tobaccoSpecialPlaces, .removedTobacco, .exportTobacco, .tobaccoAssessment, .tobaccoProceeding,
  .seizedTobacco, .chapter53Occupation, .chapter53TransferTax, .chapter53Approval, .chapter53MakingTax,
  .chapter53Registry, .chapter53Identity, .chapter53Import, .chapter53Scope, .chapter53Evidence,
  .chapter53BusinessExemption, .chapter53EventExemption, .chapter53LocalAgency, .chapter53Violation, .chapter53Forfeiture,
  .preparedPosition, .preparerFailure, .preparerLimit, .promotionClaim, .aidedReturn,
  .unfoundedReturn, .promoterSuit, .preparerDisclosure, .assessmentConsent, .errantAppraisal,
  .energyCertification, .stampCharge, .insolventPenalty, .invalidChildElection, .assessableCivil,
  .civilCourtCharge, .incorrectRefund, .foreignTrustPenalty, .foreignExchangeFailure, .unsupportedCertificate,
  .foundationRepeat, .foreignCreditChange, .taxFavoredReports, .planRecordCharge, .brokerStatementCharge,
  .oidReportingCharge, .politicalRequestCharge, .governmentServiceOffer, .undisclosedTreaty, .contributionNoticePenalty,
  .donatedVehicleStatement, .assistanceNoticeFailure, .incorrectAgencyReturn, .incorrectStatement, .statementCategories,
  .dyedTaxCharge, .inspectionRefusal, .displayFailures, .registrationDays, .facilityReporting,
  .systemPenalty, .fuelCompliance, .unfiledDeclarations, .zonePenalty, .zoneFundReturn,
  .zoneBusinessStatement, .returnAdditions, .requiredDeposits, .responsibleCharge, .underpaymentClock,
  .overpaymentClock, .interestReferences, .quarterlyRates, .dailyCompounding, .cashTaxReserve,
  .yearsToAssess, .levyAfterAssessment, .collectionTolling, .assessmentCrossSections, .refundLimitUS,
  .adjudicatedRefund, .deemedReceipt, .refundReferences]
end TaxLaw.BusinessCreditsWineCharacteristicsLaw
