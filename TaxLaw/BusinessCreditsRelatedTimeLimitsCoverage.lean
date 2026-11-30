import TaxLaw.BusinessCreditsRelatedTimeLimitsRules
namespace TaxLaw.BusinessCreditsRelatedTimeLimitsLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def relatedTimeLimitsCode : RelatedTimeLimitsQuestion → Code
  | .selfEmploymentOverlap .. => .selfEmploymentOverlap
  | .prosecutionLimit .. => .prosecutionLimit
  | .criminalReferences .. => .criminalReferences

theorem relatedTimeLimits_every_paragraph (x : RelatedTimeLimitsQuestion) :
    coveredRows (relatedTimeLimitsPlan x) (relatedTimeLimitsCode x).words ∧
    consequence ⟨relatedTimeLimitsCode x,some true,.relatedTimeLimits x⟩ = .effect (.relatedTimeLimits (decidePlan (relatedTimeLimitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def urgentProceedingsCode : UrgentProceedingsQuestion → Code
  | .urgentIncome .. => .urgentIncome
  | .urgentPolitical .. => .urgentPolitical
  | .deficiencyJeopardy .. => .deficiencyJeopardy
  | .jeopardyOtherTax .. => .jeopardyOtherTax
  | .jeopardyBond .. => .jeopardyBond
  | .unknownCashOwner .. => .unknownCashOwner
  | .receiverDeficiency .. => .receiverDeficiency
  | .receiverRemainder .. => .receiverRemainder

theorem urgentProceedings_every_paragraph (x : UrgentProceedingsQuestion) :
    coveredRows (urgentProceedingsPlan x) (urgentProceedingsCode x).words ∧
    consequence ⟨urgentProceedingsCode x,some true,.urgentProceedings x⟩ = .effect (.urgentProceedings (decidePlan (urgentProceedingsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fiscalFormalitiesCode : FiscalFormalitiesQuestion → Code
  | .stampDesign .. => .stampDesign
  | .stampProvision .. => .stampProvision
  | .stampCustody .. => .stampCustody
  | .redeemStamps .. => .redeemStamps
  | .stampChapter .. => .stampChapter
  | .foreignCoupons .. => .foreignCoupons
  | .businessRegister .. => .businessRegister
  | .registrationRoutes .. => .registrationRoutes
  | .securityForm .. => .securityForm
  | .bondRoutes .. => .bondRoutes

theorem fiscalFormalities_every_paragraph (x : FiscalFormalitiesQuestion) :
    coveredRows (fiscalFormalitiesPlan x) (fiscalFormalitiesCode x).words ∧
    consequence ⟨fiscalFormalitiesCode x,some true,.fiscalFormalities x⟩ = .effect (.fiscalFormalities (decidePlan (fiscalFormalitiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def successorDisputesCode : SuccessorDisputesQuestion → Code
  | .transfereePeriods .. => .transfereePeriods
  | .transfereeCourt .. => .transfereeCourt
  | .actingFiduciary .. => .actingFiduciary
  | .executorLiability .. => .executorLiability
  | .closingFederal .. => .closingFederal
  | .compromiseFederal .. => .compromiseFederal
  | .appealsProcess .. => .appealsProcess

theorem successorDisputes_every_paragraph (x : SuccessorDisputesQuestion) :
    coveredRows (successorDisputesPlan x) (successorDisputesCode x).words ∧
    consequence ⟨successorDisputesCode x,some true,.successorDisputes x⟩ = .effect (.successorDisputes (decidePlan (successorDisputesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def federalOffensesCode : FederalOffensesQuestion → Code
  | .revenueOffense7205 .. => .revenueOffense7205
  | .revenueOffense7206 .. => .revenueOffense7206
  | .revenueOffense7208 .. => .revenueOffense7208
  | .revenueOffense7211 .. => .revenueOffense7211
  | .revenueOffense7212 .. => .revenueOffense7212
  | .revenueOffense7213 .. => .revenueOffense7213
  | .revenueOffense7214 .. => .revenueOffense7214
  | .revenueOffense7215 .. => .revenueOffense7215
  | .revenueOffense7216 .. => .revenueOffense7216
  | .revenueOffense7217 .. => .revenueOffense7217
  | .revenueOffense7271 .. => .revenueOffense7271
  | .revenueOffense7272 .. => .revenueOffense7272
  | .revenueOffense7275 .. => .revenueOffense7275
  | .revenueOffense7213A .. => .revenueOffense7213A

theorem federalOffenses_every_paragraph (x : FederalOffensesQuestion) :
    coveredRows (federalOffensesPlan x) (federalOffensesCode x).words ∧
    consequence ⟨federalOffensesCode x,some true,.federalOffenses x⟩ = .effect (.federalOffenses (decidePlan (federalOffensesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def propertyForfeitureCode : PropertyForfeitureQuestion → Code
  | .relatedProperty .. => .relatedProperty
  | .fraudulentProperty .. => .fraudulentProperty
  | .forfeitureAction .. => .forfeitureAction
  | .perishableSale .. => .perishableSale
  | .smallForfeiture .. => .smallForfeiture
  | .forfeitureRoutes .. => .forfeitureRoutes
  | .fraudSale .. => .fraudSale
  | .passportAction .. => .passportAction

theorem propertyForfeiture_every_paragraph (x : PropertyForfeitureQuestion) :
    coveredRows (propertyForfeiturePlan x) (propertyForfeitureCode x).words ∧
    consequence ⟨propertyForfeitureCode x,some true,.propertyForfeiture x⟩ = .effect (.propertyForfeiture (decidePlan (propertyForfeiturePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def districtRemediesCode : DistrictRemediesQuestion → Code
  | .districtMatter .. => .districtMatter
  | .districtLien .. => .districtLien
  | .preparerInjunction .. => .preparerInjunction
  | .promoterInjunction .. => .promoterInjunction
  | .politicalInjunction .. => .politicalInjunction
  | .enforcementVenue .. => .enforcementVenue
  | .restraintBar .. => .restraintBar
  | .officialRefund .. => .officialRefund
  | .immediateJudicialReview .. => .immediateJudicialReview
  | .actionLinks .. => .actionLinks

theorem districtRemedies_every_paragraph (x : DistrictRemediesQuestion) :
    coveredRows (districtRemediesPlan x) (districtRemediesCode x).words ∧
    consequence ⟨districtRemediesCode x,some true,.districtRemedies x⟩ = .effect (.districtRemedies (decidePlan (districtRemediesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def treasuryDamagesCode : TreasuryDamagesQuestion → Code
  | .damagesForDisclosure .. => .damagesForDisclosure
  | .unreleasedLienDamages .. => .unreleasedLienDamages
  | .damagesAgainstIRS .. => .damagesAgainstIRS
  | .fraudInformationCase .. => .fraudInformationCase
  | .improperTrade .. => .improperTrade
  | .damagesAgainstContractor .. => .damagesAgainstContractor

theorem treasuryDamages_every_paragraph (x : TreasuryDamagesQuestion) :
    coveredRows (treasuryDamagesPlan x) (treasuryDamagesCode x).words ∧
    consequence ⟨treasuryDamagesCode x,some true,.treasuryDamages x⟩ = .effect (.treasuryDamages (decidePlan (treasuryDamagesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def recoverySuitsCode : RecoverySuitsQuestion → Code
  | .refundCourtCase .. => .refundCourtCase
  | .publicLienSale .. => .publicLienSale
  | .nondebtorRelief .. => .nondebtorRelief

theorem recoverySuits_every_paragraph (x : RecoverySuitsQuestion) :
    coveredRows (recoverySuitsPlan x) (recoverySuitsCode x).words ∧
    consequence ⟨recoverySuitsCode x,some true,.recoverySuits x⟩ = .effect (.recoverySuits (decidePlan (recoverySuitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def statusPleadingsCode : StatusPleadingsQuestion → Code
  | .organizationPetition .. => .organizationPetition
  | .workerPetition .. => .workerPetition
  | .retirementPetition .. => .retirementPetition
  | .giftPetition .. => .giftPetition
  | .interestPetition .. => .interestPetition
  | .estatePaymentPetition .. => .estatePaymentPetition

theorem statusPleadings_every_paragraph (x : StatusPleadingsQuestion) :
    coveredRows (statusPleadingsPlan x) (statusPleadingsCode x).words ∧
    consequence ⟨statusPleadingsCode x,some true,.statusPleadings x⟩ = .effect (.statusPleadings (decidePlan (statusPleadingsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def legalCostCapsCode : LegalCostCapsQuestion → Code
  | .federalTaxCosts .. => .federalTaxCosts

theorem legalCostCaps_every_paragraph (x : LegalCostCapsQuestion) :
    coveredRows (legalCostCapsPlan x) (legalCostCapsCode x).words ∧
    consequence ⟨legalCostCapsCode x,some true,.legalCostCaps x⟩ = .effect (.legalCostCaps (decidePlan (legalCostCapsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def trialAndEvidenceCode : TrialAndEvidenceQuestion → Code
  | .petitionOffice .. => .petitionOffice
  | .fraudPetitionProof .. => .fraudPetitionProof
  | .witnessTestimony .. => .witnessTestimony
  | .witnessPayment .. => .witnessPayment
  | .deficiencyRecordOrder .. => .deficiencyRecordOrder
  | .divisionReportReview .. => .divisionReportReview
  | .publicRecordOrder .. => .publicRecordOrder
  | .smallProcedure .. => .smallProcedure
  | .transfereeEvidence .. => .transfereeEvidence
  | .judicialInquiry .. => .judicialInquiry
  | .courtPersonnel .. => .courtPersonnel
  | .annualPracticeFee .. => .annualPracticeFee
  | .credibleProof .. => .credibleProof
  | .conferenceFee .. => .conferenceFee

theorem trialAndEvidence_every_paragraph (x : TrialAndEvidenceQuestion) :
    coveredRows (trialAndEvidencePlan x) (trialAndEvidenceCode x).words ∧
    consequence ⟨trialAndEvidenceCode x,some true,.trialAndEvidence x⟩ = .effect (.trialAndEvidence (decidePlan (trialAndEvidencePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def decisionAppealsCode : DecisionAppealsQuestion → Code
  | .finalityOfAppeal .. => .finalityOfAppeal
  | .appealVenue .. => .appealVenue
  | .stayingSecurity .. => .stayingSecurity
  | .securityLinks .. => .securityLinks

theorem decisionAppeals_every_paragraph (x : DecisionAppealsQuestion) :
    coveredRows (decisionAppealsPlan x) (decisionAppealsCode x).words ∧
    consequence ⟨decisionAppealsCode x,some true,.decisionAppeals x⟩ = .effect (.decisionAppeals (decidePlan (decisionAppealsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def judgeRetirementCode : JudgeRetirementQuestion → Code
  | .judicialMembers .. => .judicialMembers
  | .judicialQuorum .. => .judicialQuorum
  | .regularJudicialPay .. => .regularJudicialPay
  | .specialAssignments .. => .specialAssignments
  | .specialJudicialPay .. => .specialJudicialPay

theorem judgeRetirement_every_paragraph (x : JudgeRetirementQuestion) :
    coveredRows (judgeRetirementPlan x) (judgeRetirementCode x).words ∧
    consequence ⟨judgeRetirementCode x,some true,.judgeRetirement x⟩ = .effect (.judgeRetirement (decidePlan (judgeRetirementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def judgeSurvivorsCode : JudgeSurvivorsQuestion → Code
  | .taxJudicialSurvivors .. => .taxJudicialSurvivors

theorem judgeSurvivors_every_paragraph (x : JudgeSurvivorsQuestion) :
    coveredRows (judgeSurvivorsPlan x) (judgeSurvivorsCode x).words ∧
    consequence ⟨judgeSurvivorsCode x,some true,.judgeSurvivors x⟩ = .effect (.judgeSurvivors (decidePlan (judgeSurvivorsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def revenueProcessingCode : RevenueProcessingQuestion → Code
  | .trustMoney .. => .trustMoney
  | .deemedDelivery .. => .deemedDelivery
  | .personalPropertyResale .. => .personalPropertyResale
  | .governmentLand .. => .governmentLand
  | .bankAbatement .. => .bankAbatement
  | .separateTrustDeposit .. => .separateTrustDeposit
  | .filmReproduction .. => .filmReproduction
  | .appraisalReply .. => .appraisalReply
  | .remainderFactor .. => .remainderFactor
  | .interviewGuarantees .. => .interviewGuarantees
  | .noticeDetails .. => .noticeDetails
  | .advisorCommunications .. => .advisorCommunications

theorem revenueProcessing_every_paragraph (x : RevenueProcessingQuestion) :
    coveredRows (revenueProcessingPlan x) (revenueProcessingCode x).words ∧
    consequence ⟨revenueProcessingCode x,some true,.revenueProcessing x⟩ = .effect (.revenueProcessing (decidePlan (revenueProcessingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def marineTaxFundCode : MarineTaxFundQuestion → Code
  | .qualifiedShipFunds .. => .qualifiedShipFunds

theorem marineTaxFund_every_paragraph (x : MarineTaxFundQuestion) :
    coveredRows (marineTaxFundPlan x) (marineTaxFundCode x).words ∧
    consequence ⟨marineTaxFundCode x,some true,.marineTaxFund x⟩ = .effect (.marineTaxFund (decidePlan (marineTaxFundPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def electedYearDepositsCode : ElectedYearDepositsQuestion → Code
  | .section444Deposit .. => .section444Deposit

theorem electedYearDeposits_every_paragraph (x : ElectedYearDepositsQuestion) :
    coveredRows (electedYearDepositsPlan x) (electedYearDepositsCode x).words ∧
    consequence ⟨electedYearDepositsCode x,some true,.electedYearDeposits x⟩ = .effect (.electedYearDeposits (decidePlan (electedYearDepositsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxServiceGrantsCode : TaxServiceGrantsQuestion → Code
  | .federalBudgetGraphs .. => .federalBudgetGraphs
  | .clinicGrants .. => .clinicGrants
  | .serviceFees .. => .serviceFees
  | .identityNotices .. => .identityNotices
  | .volunteerGrants .. => .volunteerGrants

theorem taxServiceGrants_every_paragraph (x : TaxServiceGrantsQuestion) :
    coveredRows (taxServiceGrantsPlan x) (taxServiceGrantsCode x).words ∧
    consequence ⟨taxServiceGrantsCode x,some true,.taxServiceGrants x⟩ = .effect (.taxServiceGrants (decidePlan (taxServiceGrantsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .selfEmploymentOverlap => interpretationOf library relatedTimeLimitsCode relatedTimeLimitsPlan
      .relatedTimeLimits .relatedTimeLimits relatedTimeLimits_every_paragraph (.selfEmploymentOverlap ⟨true,true,false,890,320⟩)
  | .prosecutionLimit => interpretationOf library relatedTimeLimitsCode relatedTimeLimitsPlan
      .relatedTimeLimits .relatedTimeLimits relatedTimeLimits_every_paragraph (.prosecutionLimit filedComplaint)
  | .criminalReferences => interpretationOf library relatedTimeLimitsCode relatedTimeLimitsPlan
      .relatedTimeLimits .relatedTimeLimits relatedTimeLimits_every_paragraph (.criminalReferences filedComplaint)
  | .urgentIncome => interpretationOf library urgentProceedingsCode urgentProceedingsPlan
      .urgentProceedings .urgentProceedings urgentProceedings_every_paragraph (.urgentIncome (expedite .termination))
  | .urgentPolitical => interpretationOf library urgentProceedingsCode urgentProceedingsPlan
      .urgentProceedings .urgentProceedings urgentProceedings_every_paragraph (.urgentPolitical rescueExempt)
  | .deficiencyJeopardy => interpretationOf library urgentProceedingsCode urgentProceedingsPlan
      .urgentProceedings .urgentProceedings urgentProceedings_every_paragraph (.deficiencyJeopardy (expedite .jeopardy))
  | .jeopardyOtherTax => interpretationOf library urgentProceedingsCode urgentProceedingsPlan
      .urgentProceedings .urgentProceedings urgentProceedings_every_paragraph (.jeopardyOtherTax ({expedite .otherTax with immediateCollectionInDanger := true, taxAndAdditionsCents := 400000}))
  | .jeopardyBond => interpretationOf library urgentProceedingsCode urgentProceedingsPlan
      .urgentProceedings .urgentProceedings urgentProceedings_every_paragraph (.jeopardyBond (expedite .jeopardy))
  | .unknownCashOwner => interpretationOf library urgentProceedingsCode urgentProceedingsPlan
      .urgentProceedings .urgentProceedings urgentProceedings_every_paragraph (.unknownCashOwner (expedite .jeopardy))
  | .receiverDeficiency => interpretationOf library urgentProceedingsCode urgentProceedingsPlan
      .urgentProceedings .urgentProceedings urgentProceedings_every_paragraph (.receiverDeficiency receiverClaim)
  | .receiverRemainder => interpretationOf library urgentProceedingsCode urgentProceedingsPlan
      .urgentProceedings .urgentProceedings urgentProceedings_every_paragraph (.receiverRemainder receiverClaim)
  | .stampDesign => interpretationOf library fiscalFormalitiesCode fiscalFormalitiesPlan
      .fiscalFormalities .fiscalFormalities fiscalFormalities_every_paragraph (.stampDesign true)
  | .stampProvision => interpretationOf library fiscalFormalitiesCode fiscalFormalitiesPlan
      .fiscalFormalities .fiscalFormalities fiscalFormalities_every_paragraph (.stampProvision ⟨.postmasterGeneral,4,200,0,true,false,false⟩)
  | .stampCustody => interpretationOf library fiscalFormalitiesCode fiscalFormalitiesPlan
      .fiscalFormalities .fiscalFormalities fiscalFormalities_every_paragraph (.stampCustody ⟨.designatedDepositary,0,100,30,false,false,true⟩)
  | .redeemStamps => interpretationOf library fiscalFormalitiesCode fiscalFormalitiesPlan
      .fiscalFormalities .fiscalFormalities fiscalFormalities_every_paragraph (.redeemStamps redeemByDate)
  | .stampChapter => interpretationOf library fiscalFormalitiesCode fiscalFormalitiesPlan
      .fiscalFormalities .fiscalFormalities fiscalFormalities_every_paragraph (.stampChapter 0)
  | .foreignCoupons => interpretationOf library fiscalFormalitiesCode fiscalFormalitiesPlan
      .fiscalFormalities .fiscalFormalities fiscalFormalities_every_paragraph (.foreignCoupons ⟨false,true,true,false⟩)
  | .businessRegister => interpretationOf library fiscalFormalitiesCode fiscalFormalitiesPlan
      .fiscalFormalities .fiscalFormalities fiscalFormalities_every_paragraph (.businessRegister ⟨true,false,true,false⟩)
  | .registrationRoutes => interpretationOf library fiscalFormalitiesCode fiscalFormalitiesPlan
      .fiscalFormalities .fiscalFormalities fiscalFormalities_every_paragraph (.registrationRoutes 0)
  | .securityForm => interpretationOf library fiscalFormalitiesCode fiscalFormalitiesPlan
      .fiscalFormalities .fiscalFormalities fiscalFormalities_every_paragraph (.securityForm ⟨true,false,false,true⟩)
  | .bondRoutes => interpretationOf library fiscalFormalitiesCode fiscalFormalitiesPlan
      .fiscalFormalities .fiscalFormalities fiscalFormalities_every_paragraph (.bondRoutes 0)
  | .transfereePeriods => interpretationOf library successorDisputesCode successorDisputesPlan
      .successorDisputes .successorDisputes successorDisputes_every_paragraph (.transfereePeriods derivativeExample)
  | .transfereeCourt => interpretationOf library successorDisputesCode successorDisputesPlan
      .successorDisputes .successorDisputes successorDisputes_every_paragraph (.transfereeCourt derivativeExample)
  | .actingFiduciary => interpretationOf library successorDisputesCode successorDisputesPlan
      .successorDisputes .successorDisputes successorDisputes_every_paragraph (.actingFiduciary derivativeExample)
  | .executorLiability => interpretationOf library successorDisputesCode successorDisputesPlan
      .successorDisputes .successorDisputes successorDisputes_every_paragraph (.executorLiability unnotifiedExecutor)
  | .closingFederal => interpretationOf library successorDisputesCode successorDisputesPlan
      .successorDisputes .successorDisputes successorDisputes_every_paragraph (.closingFederal ⟨true,true,false,false,false⟩)
  | .compromiseFederal => interpretationOf library successorDisputesCode successorDisputesPlan
      .successorDisputes .successorDisputes successorDisputes_every_paragraph (.compromiseFederal payableOIC)
  | .appealsProcess => interpretationOf library successorDisputesCode successorDisputesPlan
      .successorDisputes .successorDisputes successorDisputes_every_paragraph (.appealsProcess ⟨.appeals,true,false,true,.charitable,true⟩)
  | .revenueOffense7205 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7205 (foundOffense .wagesFalse))
  | .revenueOffense7206 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7206 (foundOffense .perjury))
  | .revenueOffense7208 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7208 (foundOffense .stampForgery))
  | .revenueOffense7211 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7211 (foundOffense .suggestedTax))
  | .revenueOffense7212 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7212 (foundOffense .obstruction))
  | .revenueOffense7213 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7213 (foundOffense .federalDisclosure))
  | .revenueOffense7214 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7214 (foundOffense .extortion))
  | .revenueOffense7215 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7215 (foundOffense .trustCollection))
  | .revenueOffense7216 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7216 (foundOffense .disclosure7216))
  | .revenueOffense7217 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7217 (foundOffense .auditRequest))
  | .revenueOffense7271 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7271 (foundOffense .stampHandling))
  | .revenueOffense7272 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7272 (foundOffense .registerOrdinary))
  | .revenueOffense7275 => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7275 (foundOffense .airTicket))
  | .revenueOffense7213A => interpretationOf library federalOffensesCode federalOffensesPlan
      .federalOffenses .federalOffenses federalOffenses_every_paragraph (.revenueOffense7213A (foundOffense .inspectFederal))
  | .relatedProperty => interpretationOf library propertyForfeitureCode propertyForfeiturePlan
      .propertyForfeiture .propertyForfeiture propertyForfeiture_every_paragraph (.relatedProperty seizedLot)
  | .fraudulentProperty => interpretationOf library propertyForfeitureCode propertyForfeiturePlan
      .propertyForfeiture .propertyForfeiture propertyForfeiture_every_paragraph (.fraudulentProperty ({seizedLot with kind := .paper7207}))
  | .forfeitureAction => interpretationOf library propertyForfeitureCode propertyForfeiturePlan
      .propertyForfeiture .propertyForfeiture propertyForfeiture_every_paragraph (.forfeitureAction seizedLot)
  | .perishableSale => interpretationOf library propertyForfeitureCode propertyForfeiturePlan
      .propertyForfeiture .propertyForfeiture propertyForfeiture_every_paragraph (.perishableSale seizedPerishable)
  | .smallForfeiture => interpretationOf library propertyForfeitureCode propertyForfeiturePlan
      .propertyForfeiture .propertyForfeiture propertyForfeiture_every_paragraph (.smallForfeiture seizedLot)
  | .forfeitureRoutes => interpretationOf library propertyForfeitureCode propertyForfeiturePlan
      .propertyForfeiture .propertyForfeiture propertyForfeiture_every_paragraph (.forfeitureRoutes 0)
  | .fraudSale => interpretationOf library propertyForfeitureCode propertyForfeiturePlan
      .propertyForfeiture .propertyForfeiture propertyForfeiture_every_paragraph (.fraudSale ⟨true,false,301⟩)
  | .passportAction => interpretationOf library propertyForfeitureCode propertyForfeiturePlan
      .propertyForfeiture .propertyForfeiture propertyForfeiture_every_paragraph (.passportAction passportYear2025)
  | .districtMatter => interpretationOf library districtRemediesCode districtRemediesPlan
      .districtRemedies .districtRemedies districtRemedies_every_paragraph (.districtMatter ⟨.injury,true,true⟩)
  | .districtLien => interpretationOf library districtRemediesCode districtRemediesPlan
      .districtRemedies .districtRemedies districtRemedies_every_paragraph (.districtLien ⟨⟨true,true,true,false,true⟩,true,true,false,false,true,15000,750⟩)
  | .preparerInjunction => interpretationOf library districtRemediesCode districtRemediesPlan
      .districtRemedies .districtRemedies districtRemedies_every_paragraph (.preparerInjunction recurringConduct)
  | .promoterInjunction => interpretationOf library districtRemediesCode districtRemediesPlan
      .districtRemedies .districtRemedies districtRemedies_every_paragraph (.promoterInjunction ({recurringConduct with finding := .treasury330}))
  | .politicalInjunction => interpretationOf library districtRemediesCode districtRemediesPlan
      .districtRemedies .districtRemedies districtRemedies_every_paragraph (.politicalInjunction ⟨true,true,true,true,true,true⟩)
  | .enforcementVenue => interpretationOf library districtRemediesCode districtRemediesPlan
      .districtRemedies .districtRemedies districtRemedies_every_paragraph (.enforcementVenue 0)
  | .restraintBar => interpretationOf library districtRemediesCode districtRemediesPlan
      .districtRemedies .districtRemedies districtRemedies_every_paragraph (.restraintBar (⟨.assessment,some .urgent7429b⟩))
  | .officialRefund => interpretationOf library districtRemediesCode districtRemediesPlan
      .districtRemedies .districtRemedies districtRemedies_every_paragraph (.officialRefund ⟨true,false,4100,300⟩)
  | .immediateJudicialReview => interpretationOf library districtRemediesCode districtRemediesPlan
      .districtRemedies .districtRemedies districtRemedies_every_paragraph (.immediateJudicialReview heardPromptly)
  | .actionLinks => interpretationOf library districtRemediesCode districtRemediesPlan
      .districtRemedies .districtRemedies districtRemedies_every_paragraph (.actionLinks 0)
  | .damagesForDisclosure => interpretationOf library treasuryDamagesCode treasuryDamagesPlan
      .treasuryDamages .treasuryDamages treasuryDamages_every_paragraph (.damagesForDisclosure improperBackup)
  | .unreleasedLienDamages => interpretationOf library treasuryDamagesCode treasuryDamagesPlan
      .treasuryDamages .treasuryDamages treasuryDamages_every_paragraph (.unreleasedLienDamages (TaxLaw.TraderRights.damagesCase .lien6325KnowingOrNegligent))
  | .damagesAgainstIRS => interpretationOf library treasuryDamagesCode treasuryDamagesPlan
      .treasuryDamages .treasuryDamages treasuryDamages_every_paragraph (.damagesAgainstIRS (TaxLaw.TraderRights.damagesCase .irsCollectionRecklessOrIntentional))
  | .fraudInformationCase => interpretationOf library treasuryDamagesCode treasuryDamagesPlan
      .treasuryDamages .treasuryDamages treasuryDamages_every_paragraph (.fraudInformationCase fraudulentWageReport)
  | .improperTrade => interpretationOf library treasuryDamagesCode treasuryDamagesPlan
      .treasuryDamages .treasuryDamages treasuryDamages_every_paragraph (.improperTrade improperExchange)
  | .damagesAgainstContractor => interpretationOf library treasuryDamagesCode treasuryDamagesPlan
      .treasuryDamages .treasuryDamages treasuryDamages_every_paragraph (.damagesAgainstContractor qualifiedContractCase)
  | .refundCourtCase => interpretationOf library recoverySuitsCode recoverySuitsPlan
      .recoverySuits .recoverySuits recoverySuits_every_paragraph (.refundCourtCase installmentSuit)
  | .publicLienSale => interpretationOf library recoverySuitsCode recoverySuitsPlan
      .recoverySuits .recoverySuits recoverySuits_every_paragraph (.publicLienSale nonjudicialLot)
  | .nondebtorRelief => interpretationOf library recoverySuitsCode recoverySuitsPlan
      .recoverySuits .recoverySuits recoverySuits_every_paragraph (.nondebtorRelief injuredLot)
  | .organizationPetition => interpretationOf library statusPleadingsCode statusPleadingsPlan
      .statusPleadings .statusPleadings statusPleadings_every_paragraph (.organizationPetition contestedGift)
  | .workerPetition => interpretationOf library statusPleadingsCode statusPleadingsPlan
      .statusPleadings .statusPleadings statusPleadings_every_paragraph (.workerPetition employmentHearing)
  | .retirementPetition => interpretationOf library statusPleadingsCode statusPleadingsPlan
      .statusPleadings .statusPleadings statusPleadings_every_paragraph (.retirementPetition (litigant .plan401 .administrator))
  | .giftPetition => interpretationOf library statusPleadingsCode statusPleadingsPlan
      .statusPleadings .statusPleadings statusPleadings_every_paragraph (.giftPetition (litigant .gift .donor))
  | .interestPetition => interpretationOf library statusPleadingsCode statusPleadingsPlan
      .statusPleadings .statusPleadings statusPleadings_every_paragraph (.interestPetition (litigant .bond .prospectiveIssuer))
  | .estatePaymentPetition => interpretationOf library statusPleadingsCode statusPleadingsPlan
      .statusPleadings .statusPleadings statusPleadings_every_paragraph (.estatePaymentPetition (litigant .installmentDefault .executor))
  | .federalTaxCosts => interpretationOf library legalCostCapsCode legalCostCapsPlan
      .legalCostCaps .legalCostCaps legalCostCaps_every_paragraph (.federalTaxCosts feesFromLastOffer)
  | .petitionOffice => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.petitionOffice blockedFiling)
  | .fraudPetitionProof => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.fraudPetitionProof ⟨false,true,false,4958⟩)
  | .witnessTestimony => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.witnessTestimony ⟨.special,true,true,true,.none⟩)
  | .witnessPayment => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.witnessPayment ⟨true,true,40,80,200⟩)
  | .deficiencyRecordOrder => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.deficiencyRecordOrder enteredJudgment)
  | .divisionReportReview => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.divisionReportReview enteredJudgment)
  | .publicRecordOrder => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.publicRecordOrder enteredJudgment)
  | .smallProcedure => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.smallProcedure (TaxLaw.Proceedings.twoYears .incomeYear))
  | .transfereeEvidence => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.transfereeEvidence 0)
  | .judicialInquiry => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.judicialInquiry ⟨true,true,true,250,400⟩)
  | .courtPersonnel => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.courtPersonnel ⟨.lawClerk,true,true,true,true,12,900,21,[.adverse,.equality]⟩)
  | .annualPracticeFee => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.annualPracticeFee ⟨true,false,20,12⟩)
  | .credibleProof => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.credibleProof TaxLaw.TraderRights.credible)
  | .conferenceFee => interpretationOf library trialAndEvidenceCode trialAndEvidencePlan
      .trialAndEvidence .trialAndEvidence trialAndEvidence_every_paragraph (.conferenceFee ⟨true,false,20,12⟩)
  | .finalityOfAppeal => interpretationOf library decisionAppealsCode decisionAppealsPlan
      .decisionAppeals .decisionAppeals decisionAppeals_every_paragraph (.finalityOfAppeal successfulAppeal)
  | .appealVenue => interpretationOf library decisionAppealsCode decisionAppealsPlan
      .decisionAppeals .decisionAppeals decisionAppeals_every_paragraph (.appealVenue successfulAppeal)
  | .stayingSecurity => interpretationOf library decisionAppealsCode decisionAppealsPlan
      .decisionAppeals .decisionAppeals decisionAppeals_every_paragraph (.stayingSecurity successfulAppeal)
  | .securityLinks => interpretationOf library decisionAppealsCode decisionAppealsPlan
      .decisionAppeals .decisionAppeals decisionAppeals_every_paragraph (.securityLinks successfulAppeal)
  | .judicialMembers => interpretationOf library judgeRetirementCode judgeRetirementPlan
      .judgeRetirement .judgeRetirement judgeRetirement_every_paragraph (.judicialMembers (retiredJudge false))
  | .judicialQuorum => interpretationOf library judgeRetirementCode judgeRetirementPlan
      .judgeRetirement .judgeRetirement judgeRetirement_every_paragraph (.judicialQuorum (retiredJudge false))
  | .regularJudicialPay => interpretationOf library judgeRetirementCode judgeRetirementPlan
      .judgeRetirement .judgeRetirement judgeRetirement_every_paragraph (.regularJudicialPay (retiredJudge false))
  | .specialAssignments => interpretationOf library judgeRetirementCode judgeRetirementPlan
      .judgeRetirement .judgeRetirement judgeRetirement_every_paragraph (.specialAssignments (retiredJudge true))
  | .specialJudicialPay => interpretationOf library judgeRetirementCode judgeRetirementPlan
      .judgeRetirement .judgeRetirement judgeRetirement_every_paragraph (.specialJudicialPay (retiredJudge true))
  | .taxJudicialSurvivors => interpretationOf library judgeSurvivorsCode judgeSurvivorsPlan
      .judgeSurvivors .judgeSurvivors judgeSurvivors_every_paragraph (.taxJudicialSurvivors survivingJudgeFamily)
  | .trustMoney => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.trustMoney fridayCollection)
  | .deemedDelivery => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.deemedDelivery properPost)
  | .personalPropertyResale => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.personalPropertyResale ({saleBack with personal := true, stillHeld := false}))
  | .governmentLand => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.governmentLand saleBack)
  | .bankAbatement => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.bankAbatement ⟨true,false,true,false,false,true,50000,0,30000,200⟩)
  | .separateTrustDeposit => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.separateTrustDeposit fridayCollection)
  | .filmReproduction => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.filmReproduction ⟨true,true,false⟩)
  | .appraisalReply => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.appraisalReply ⟨⟨2025,4,1⟩,⟨2025,5,1⟩,12,240000,true,true,true⟩)
  | .remainderFactor => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.remainderFactor (TaxLaw.Examination.transfer 5 1))
  | .interviewGuarantees => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.interviewGuarantees consultation)
  | .noticeDetails => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.noticeDetails ⟨.matching,200,20,10,30,false,true⟩)
  | .advisorCommunications => interpretationOf library revenueProcessingCode revenueProcessingPlan
      .revenueProcessing .revenueProcessing revenueProcessing_every_paragraph (.advisorCommunications attorneyAnalog)
  | .qualifiedShipFunds => interpretationOf library marineTaxFundCode marineTaxFundPlan
      .marineTaxFund .marineTaxFund marineTaxFund_every_paragraph (.qualifiedShipFunds principalFleet)
  | .section444Deposit => interpretationOf library electedYearDepositsCode electedYearDepositsPlan
      .electedYearDeposits .electedYearDeposits electedYearDeposits_every_paragraph (.section444Deposit payAfterElection)
  | .federalBudgetGraphs => interpretationOf library taxServiceGrantsCode taxServiceGrantsPlan
      .taxServiceGrants .taxServiceGrants taxServiceGrants_every_paragraph (.federalBudgetGraphs ⟨2024,10,5,5,32,4,15,11,4,14,29,35,10,23,3⟩)
  | .clinicGrants => interpretationOf library taxServiceGrantsCode taxServiceGrantsPlan
      .taxServiceGrants .taxServiceGrants taxServiceGrants_every_paragraph (.clinicGrants freeAgency)
  | .serviceFees => interpretationOf library taxServiceGrantsCode taxServiceGrantsPlan
      .taxServiceGrants .taxServiceGrants taxServiceGrants_every_paragraph (.serviceFees ⟨.planDetermination,300,0,0,5,false,false,true⟩)
  | .identityNotices => interpretationOf library taxServiceGrantsCode taxServiceGrantsPlan
      .taxServiceGrants .taxServiceGrants taxServiceGrants_every_paragraph (.identityNotices (⟨true,false,true,true,true,some true,none,none,none⟩))
  | .volunteerGrants => interpretationOf library taxServiceGrantsCode taxServiceGrantsPlan
      .taxServiceGrants .taxServiceGrants taxServiceGrants_every_paragraph (.volunteerGrants freeAgency)

def catalog : List Code := [
  .selfEmploymentOverlap, .prosecutionLimit, .criminalReferences, .urgentIncome, .urgentPolitical,
  .deficiencyJeopardy, .jeopardyOtherTax, .jeopardyBond, .unknownCashOwner, .receiverDeficiency,
  .receiverRemainder, .stampDesign, .stampProvision, .stampCustody, .redeemStamps,
  .stampChapter, .foreignCoupons, .businessRegister, .registrationRoutes, .securityForm,
  .bondRoutes, .transfereePeriods, .transfereeCourt, .actingFiduciary, .executorLiability,
  .closingFederal, .compromiseFederal, .appealsProcess, .revenueOffense7205, .revenueOffense7206,
  .revenueOffense7208, .revenueOffense7211, .revenueOffense7212, .revenueOffense7213, .revenueOffense7214,
  .revenueOffense7215, .revenueOffense7216, .revenueOffense7217, .revenueOffense7271, .revenueOffense7272,
  .revenueOffense7275, .revenueOffense7213A, .relatedProperty, .fraudulentProperty, .forfeitureAction,
  .perishableSale, .smallForfeiture, .forfeitureRoutes, .fraudSale, .passportAction,
  .districtMatter, .districtLien, .preparerInjunction, .promoterInjunction, .politicalInjunction,
  .enforcementVenue, .restraintBar, .officialRefund, .immediateJudicialReview, .actionLinks,
  .damagesForDisclosure, .unreleasedLienDamages, .damagesAgainstIRS, .fraudInformationCase, .improperTrade,
  .damagesAgainstContractor, .refundCourtCase, .publicLienSale, .nondebtorRelief, .organizationPetition,
  .workerPetition, .retirementPetition, .giftPetition, .interestPetition, .estatePaymentPetition,
  .federalTaxCosts, .petitionOffice, .fraudPetitionProof, .witnessTestimony, .witnessPayment,
  .deficiencyRecordOrder, .divisionReportReview, .publicRecordOrder, .smallProcedure, .transfereeEvidence,
  .judicialInquiry, .courtPersonnel, .annualPracticeFee, .credibleProof, .conferenceFee,
  .finalityOfAppeal, .appealVenue, .stayingSecurity, .securityLinks, .judicialMembers,
  .judicialQuorum, .regularJudicialPay, .specialAssignments, .specialJudicialPay, .taxJudicialSurvivors,
  .trustMoney, .deemedDelivery, .personalPropertyResale, .governmentLand, .bankAbatement,
  .separateTrustDeposit, .filmReproduction, .appraisalReply, .remainderFactor, .interviewGuarantees,
  .noticeDetails, .advisorCommunications, .qualifiedShipFunds, .section444Deposit, .federalBudgetGraphs,
  .clinicGrants, .serviceFees, .identityNotices, .volunteerGrants]
end TaxLaw.BusinessCreditsRelatedTimeLimitsLaw
