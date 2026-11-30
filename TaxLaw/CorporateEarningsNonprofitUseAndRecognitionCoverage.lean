import TaxLaw.CorporateEarningsNonprofitUseAndRecognitionRules
namespace TaxLaw.CorporateEarningsNonprofitUseAndRecognitionLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def nonprofitUseAndRecognitionCode : RegisteredNonprofit → Code
  | .tax23701 .. => .tax23701
  | .tax23702 .. => .tax23702
  | .tax23703 .. => .tax23703
  | .tax23703z5 .. => .tax23703z5
  | .tax23703z7 .. => .tax23703z7
  | .tax23704 .. => .tax23704
  | .tax23704z4 .. => .tax23704z4
  | .tax23704z5 .. => .tax23704z5
  | .tax23704z6 .. => .tax23704z6
  | .tax23705 .. => .tax23705
  | .tax23740 .. => .tax23740

theorem nonprofitUseAndRecognition_every_paragraph (x : RegisteredNonprofit) :
    coveredRows (nonprofitUseAndRecognitionPlan x) (nonprofitUseAndRecognitionCode x).words ∧
    consequence ⟨nonprofitUseAndRecognitionCode x,some true,.nonprofitUseAndRecognition x⟩ = .effect (.nonprofitUseAndRecognition (decidePlan (nonprofitUseAndRecognitionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def charteredExemptUsesCode : OrganizationIncomeEvent → Code
  | .tax23707 .. => .tax23707
  | .tax23708 .. => .tax23708
  | .tax23709 .. => .tax23709
  | .tax23712 .. => .tax23712
  | .tax23731 .. => .tax23731
  | .tax23732 .. => .tax23732
  | .tax23734 .. => .tax23734
  | .tax23735 .. => .tax23735
  | .tax23736 .. => .tax23736
  | .tax23736z1 .. => .tax23736z1
  | .tax23737 .. => .tax23737

theorem charteredExemptUses_every_paragraph (x : OrganizationIncomeEvent) :
    coveredRows (charteredExemptUsesPlan x) (charteredExemptUsesCode x).words ∧
    consequence ⟨charteredExemptUsesCode x,some true,.charteredExemptUses x⟩ = .effect (.charteredExemptUses (decidePlan (charteredExemptUsesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localCreditCertificatesCode : ClaimOnStateTax → Code
  | .tax17053z12 .. => .tax17053z12
  | .tax23608 .. => .tax23608
  | .tax17053z6 .. => .tax17053z6
  | .tax23624 .. => .tax23624
  | .tax17053z30 .. => .tax17053z30
  | .tax23630 .. => .tax23630
  | .tax17053z42 .. => .tax17053z42
  | .tax23642 .. => .tax23642
  | .tax17053z40 .. => .tax17053z40
  | .tax23640 .. => .tax23640
  | .tax17053z64 .. => .tax17053z64
  | .tax23664 .. => .tax23664
  | .tax17053z82 .. => .tax17053z82
  | .tax23682 .. => .tax23682
  | .tax17053z87 .. => .tax17053z87
  | .tax23687 .. => .tax23687

theorem localCreditCertificates_every_paragraph (x : ClaimOnStateTax) :
    coveredRows (localCreditCertificatesPlan x) (localCreditCertificatesCode x).words ∧
    consequence ⟨localCreditCertificatesCode x,some true,.localCreditCertificates x⟩ = .effect (.localCreditCertificates (decidePlan (localCreditCertificatesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateEmploymentAndTransferCode : EmploymentCreditEvent → Code
  | .tax17053z88z5 .. => .tax17053z88z5
  | .tax23688z5 .. => .tax23688z5
  | .tax17053z7 .. => .tax17053z7
  | .tax23621 .. => .tax23621
  | .tax17053z80 .. => .tax17053z80
  | .tax23629 .. => .tax23629
  | .tax17053z71 .. => .tax17053z71
  | .tax23628 .. => .tax23628
  | .tax23636 .. => .tax23636
  | .tax23663 .. => .tax23663

theorem stateEmploymentAndTransfer_every_paragraph (x : EmploymentCreditEvent) :
    coveredRows (stateEmploymentAndTransferPlan x) (stateEmploymentAndTransferCode x).words ∧
    consequence ⟨stateEmploymentAndTransferCode x,some true,.stateEmploymentAndTransfer x⟩ = .effect (.stateEmploymentAndTransfer (decidePlan (stateEmploymentAndTransferPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def twoRestorationRoundsCode : RestorationTaxYears → Code
  | .tax23691 .. => .tax23691
  | .tax17053z91 .. => .tax17053z91
  | .tax23692 .. => .tax23692
  | .tax17053z92 .. => .tax17053z92

theorem twoRestorationRounds_every_paragraph (x : RestorationTaxYears) :
    coveredRows (twoRestorationRoundsPlan x) (twoRestorationRoundsCode x).words ∧
    consequence ⟨twoRestorationRoundsCode x,some true,.twoRestorationRounds x⟩ = .effect (.twoRestorationRounds (decidePlan (twoRestorationRoundsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateCompetesMilestonesCode : JointJobsBids → Code
  | .tax17059z2 .. => .tax17059z2
  | .tax23689 .. => .tax23689

theorem stateCompetesMilestones_every_paragraph (x : JointJobsBids) :
    coveredRows (stateCompetesMilestonesPlan x) (stateCompetesMilestonesCode x).words ∧
    consequence ⟨stateCompetesMilestonesCode x,some true,.stateCompetesMilestones x⟩ = .effect (.stateCompetesMilestones (decidePlan (stateCompetesMilestonesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateLabElectionCode : LabCreditYear → Code
  | .tax23609 .. => .tax23609

theorem stateLabElection_every_paragraph (x : LabCreditYear) :
    coveredRows (stateLabElectionPlan x) (stateLabElectionCode x).words ∧
    consequence ⟨stateLabElectionCode x,some true,.stateLabElection x⟩ = .effect (.stateLabElection (decidePlan (stateLabElectionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def areaEmploymentLimitCode : NewEmploymentRequest → Code
  | .tax23626 .. => .tax23626
  | .tax17053z73 .. => .tax17053z73

theorem areaEmploymentLimit_every_paragraph (x : NewEmploymentRequest) :
    coveredRows (areaEmploymentLimitPlan x) (areaEmploymentLimitCode x).words ∧
    consequence ⟨areaEmploymentLimitCode x,some true,.areaEmploymentLimit x⟩ = .effect (.areaEmploymentLimit (decidePlan (areaEmploymentLimitPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def basisAndHousingSalesCode : AffordableHousingAward → Code
  | .tax23610z5y20269314 .. => .tax23610z5y20269314
  | .tax23610z5y5 .. => .tax23610z5y5
  | .tax17058y20269313 .. => .tax17058y20269313
  | .tax17058y5 .. => .tax17058y5

theorem basisAndHousingSales_every_paragraph (x : AffordableHousingAward) :
    coveredRows (basisAndHousingSalesPlan x) (basisAndHousingSalesCode x).words ∧
    consequence ⟨basisAndHousingSalesCode x,some true,.basisAndHousingSales x⟩ = .effect (.basisAndHousingSales (decidePlan (basisAndHousingSalesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def designatedStudioClaimsCode : DesignatedFilmStage → Code
  | .tax23696 .. => .tax23696
  | .tax23698z3 .. => .tax23698z3
  | .tax17053z98z3 .. => .tax17053z98z3

theorem designatedStudioClaims_every_paragraph (x : DesignatedFilmStage) :
    coveredRows (designatedStudioClaimsPlan x) (designatedStudioClaimsCode x).words ∧
    consequence ⟨designatedStudioClaimsCode x,some true,.designatedStudioClaims x⟩ = .effect (.designatedStudioClaims (decidePlan (designatedStudioClaimsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def historicalFilmAwardsCode : ClosedFilmRounds → Code
  | .tax23685 .. => .tax23685
  | .tax17053z85 .. => .tax17053z85
  | .tax23695 .. => .tax23695
  | .tax17053z95 .. => .tax17053z95

theorem historicalFilmAwards_every_paragraph (x : ClosedFilmRounds) :
    coveredRows (historicalFilmAwardsPlan x) (historicalFilmAwardsCode x).words ∧
    consequence ⟨historicalFilmAwardsCode x,some true,.historicalFilmAwards x⟩ = .effect (.historicalFilmAwards (decidePlan (historicalFilmAwardsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ordinaryAndStageCreditCode : SoundstageOrSeries → Code
  | .tax23698 .. => .tax23698
  | .tax17053z98 .. => .tax17053z98

theorem ordinaryAndStageCredit_every_paragraph (x : SoundstageOrSeries) :
    coveredRows (ordinaryAndStageCreditPlan x) (ordinaryAndStageCreditCode x).words ∧
    consequence ⟨ordinaryAndStageCreditCode x,some true,.ordinaryAndStageCredit x⟩ = .effect (.ordinaryAndStageCredit (decidePlan (ordinaryAndStageCreditPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fourthFilmProgramCode : FourthYearProduction → Code
  | .tax23698z1 .. => .tax23698z1
  | .tax17053z98z1 .. => .tax17053z98z1

theorem fourthFilmProgram_every_paragraph (x : FourthYearProduction) :
    coveredRows (fourthFilmProgramPlan x) (fourthFilmProgramCode x).words ∧
    consequence ⟨fourthFilmProgramCode x,some true,.fourthFilmProgram x⟩ = .effect (.fourthFilmProgram (decidePlan (fourthFilmProgramPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateSpecialBodiesCode : ExemptionOrStanding → Code
  | .tax23305c .. => .tax23305c
  | .tax23305e .. => .tax23305e
  | .tax23701a .. => .tax23701a
  | .tax23701d .. => .tax23701d
  | .tax23701f .. => .tax23701f
  | .tax23701h .. => .tax23701h
  | .tax23701l .. => .tax23701l
  | .tax23701n .. => .tax23701n
  | .tax23701r .. => .tax23701r
  | .tax23701s .. => .tax23701s
  | .tax23701t .. => .tax23701t
  | .tax23701u .. => .tax23701u
  | .tax23701v .. => .tax23701v
  | .tax23701x .. => .tax23701x

theorem stateSpecialBodies_every_paragraph (x : ExemptionOrStanding) :
    coveredRows (stateSpecialBodiesPlan x) (stateSpecialBodiesCode x).words ∧
    consequence ⟨stateSpecialBodiesCode x,some true,.stateSpecialBodies x⟩ = .effect (.stateSpecialBodies (decidePlan (stateSpecialBodiesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def statutoryEmployeeStockCode : PostGrantRightsQuery → Code
  | .code421 .. => .code421
  | .code422 .. => .code422
  | .code423 .. => .code423
  | .code424 .. => .code424

theorem statutoryEmployeeStock_every_paragraph (x : PostGrantRightsQuery) :
    coveredRows (statutoryEmployeeStockPlan x) (statutoryEmployeeStockCode x).words ∧
    consequence ⟨statutoryEmployeeStockCode x,some true,.statutoryEmployeeStock x⟩ = .effect (.statutoryEmployeeStock (decidePlan (statutoryEmployeeStockPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def nonlocalPensionEmployeesCode : PensionsAcrossBordersQuery → Code
  | .code404A .. => .code404A
  | .code406 .. => .code406
  | .code407 .. => .code407

theorem nonlocalPensionEmployees_every_paragraph (x : PensionsAcrossBordersQuery) :
    coveredRows (nonlocalPensionEmployeesPlan x) (nonlocalPensionEmployeesCode x).words ∧
    consequence ⟨nonlocalPensionEmployeesCode x,some true,.nonlocalPensionEmployees x⟩ = .effect (.nonlocalPensionEmployees (decidePlan (nonlocalPensionEmployeesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deferralTaxYearCode : EligibilityAndDeferralQuery → Code
  | .code409A .. => .code409A
  | .code457 .. => .code457
  | .code457A .. => .code457A

theorem deferralTaxYear_every_paragraph (x : EligibilityAndDeferralQuery) :
    coveredRows (deferralTaxYearPlan x) (deferralTaxYearCode x).words ∧
    consequence ⟨deferralTaxYearCode x,some true,.deferralTaxYear x⟩ = .effect (.deferralTaxYear (decidePlan (deferralTaxYearPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def welfareFundingCostsCode : EmployeeHealthFundingQuery → Code
  | .code419 .. => .code419
  | .code419A .. => .code419A

theorem welfareFundingCosts_every_paragraph (x : EmployeeHealthFundingQuery) :
    coveredRows (welfareFundingCostsPlan x) (welfareFundingCostsCode x).words ∧
    consequence ⟨welfareFundingCostsCode x,some true,.welfareFundingCosts x⟩ = .effect (.welfareFundingCosts (decidePlan (welfareFundingCostsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def pensionFundsForMedicalCode : EarmarkingPensionCashQuery → Code
  | .code420 .. => .code420

theorem pensionFundsForMedical_every_paragraph (x : EarmarkingPensionCashQuery) :
    coveredRows (pensionFundsForMedicalPlan x) (pensionFundsForMedicalCode x).words ∧
    consequence ⟨pensionFundsForMedicalCode x,some true,.pensionFundsForMedical x⟩ = .effect (.pensionFundsForMedical (decidePlan (pensionFundsForMedicalPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enrollingWorkersCode : WhenPensionsOpenQuery → Code
  | .code410 .. => .code410
  | .code414A .. => .code414A

theorem enrollingWorkers_every_paragraph (x : WhenPensionsOpenQuery) :
    coveredRows (enrollingWorkersPlan x) (enrollingWorkersCode x).words ∧
    consequence ⟨enrollingWorkersCode x,some true,.enrollingWorkers x⟩ = .effect (.enrollingWorkers (decidePlan (enrollingWorkersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def survivingParticipantCode : KeyAndSurvivorCoverageQuery → Code
  | .code416 .. => .code416
  | .code417 .. => .code417

theorem survivingParticipant_every_paragraph (x : KeyAndSurvivorCoverageQuery) :
    coveredRows (survivingParticipantPlan x) (survivingParticipantCode x).words ∧
    consequence ⟨survivingParticipantCode x,some true,.survivingParticipant x⟩ = .effect (.survivingParticipant (decidePlan (survivingParticipantPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def vestingOfFundedBenefitCode : ProtectedPensionTermsQuery → Code
  | .code411 .. => .code411

theorem vestingOfFundedBenefit_every_paragraph (x : ProtectedPensionTermsQuery) :
    coveredRows (vestingOfFundedBenefitPlan x) (vestingOfFundedBenefitCode x).words ∧
    consequence ⟨vestingOfFundedBenefitCode x,some true,.vestingOfFundedBenefit x⟩ = .effect (.vestingOfFundedBenefit (decidePlan (vestingOfFundedBenefitPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def employerPensionResponsibilityCode : SharedFundingDutiesQuery → Code
  | .code412 .. => .code412
  | .code413 .. => .code413

theorem employerPensionResponsibility_every_paragraph (x : SharedFundingDutiesQuery) :
    coveredRows (employerPensionResponsibilityPlan x) (employerPensionResponsibilityCode x).words ∧
    consequence ⟨employerPensionResponsibilityCode x,some true,.employerPensionResponsibility x⟩ = .effect (.employerPensionResponsibility (decidePlan (employerPensionResponsibilityPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def maximumCombinedBenefitsCode : IndexedPensionAmountsQuery → Code
  | .code415 .. => .code415

theorem maximumCombinedBenefits_every_paragraph (x : IndexedPensionAmountsQuery) :
    coveredRows (maximumCombinedBenefitsPlan x) (maximumCombinedBenefitsCode x).words ∧
    consequence ⟨maximumCombinedBenefitsCode x,some true,.maximumCombinedBenefits x⟩ = .effect (.maximumCombinedBenefits (decidePlan (maximumCombinedBenefitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def insufficientPensionAssetsCode : UnderfundedPlanRestrictionsQuery → Code
  | .code418E .. => .code418E
  | .code436 .. => .code436

theorem insufficientPensionAssets_every_paragraph (x : UnderfundedPlanRestrictionsQuery) :
    coveredRows (insufficientPensionAssetsPlan x) (insufficientPensionAssetsCode x).words ∧
    consequence ⟨insufficientPensionAssetsCode x,some true,.insufficientPensionAssets x⟩ = .effect (.insufficientPensionAssets (decidePlan (insufficientPensionAssetsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fundingOfCollectivePensionsCode : CollectiveLedgerTargetsQuery → Code
  | .code431 .. => .code431
  | .code433 .. => .code433

theorem fundingOfCollectivePensions_every_paragraph (x : CollectiveLedgerTargetsQuery) :
    coveredRows (fundingOfCollectivePensionsPlan x) (fundingOfCollectivePensionsCode x).words ∧
    consequence ⟨fundingOfCollectivePensionsCode x,some true,.fundingOfCollectivePensions x⟩ = .effect (.fundingOfCollectivePensions (decidePlan (fundingOfCollectivePensionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def targetOfSingleSponsorCode : IndividualFundingDutyQuery → Code
  | .code430 .. => .code430

theorem targetOfSingleSponsor_every_paragraph (x : IndividualFundingDutyQuery) :
    coveredRows (targetOfSingleSponsorPlan x) (targetOfSingleSponsorCode x).words ∧
    consequence ⟨targetOfSingleSponsorCode x,some true,.targetOfSingleSponsor x⟩ = .effect (.targetOfSingleSponsor (decidePlan (targetOfSingleSponsorPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def progressInBargainedRecoveryCode : EndangeredPensionProgramQuery → Code
  | .code432 .. => .code432

theorem progressInBargainedRecovery_every_paragraph (x : EndangeredPensionProgramQuery) :
    coveredRows (progressInBargainedRecoveryPlan x) (progressInBargainedRecoveryCode x).words ∧
    consequence ⟨progressInBargainedRecoveryCode x,some true,.progressInBargainedRecovery x⟩ = .effect (.progressInBargainedRecovery (decidePlan (progressInBargainedRecoveryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def participantStockSafeguardsCode : WorkerSharesAndDistributionsQuery → Code
  | .code409 .. => .code409

theorem participantStockSafeguards_every_paragraph (x : WorkerSharesAndDistributionsQuery) :
    coveredRows (participantStockSafeguardsPlan x) (participantStockSafeguardsCode x).words ∧
    consequence ⟨participantStockSafeguardsCode x,some true,.participantStockSafeguards x⟩ = .effect (.participantStockSafeguards (decidePlan (participantStockSafeguardsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def sponsorsEmployeePlansCode : ExpenseOfContributionsQuery → Code
  | .code404 .. => .code404

theorem sponsorsEmployeePlans_every_paragraph (x : ExpenseOfContributionsQuery) :
    coveredRows (sponsorsEmployeePlansPlan x) (sponsorsEmployeePlansCode x).words ∧
    consequence ⟨sponsorsEmployeePlansCode x,some true,.sponsorsEmployeePlans x⟩ = .effect (.sponsorsEmployeePlans (decidePlan (sponsorsEmployeePlansPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def annualTaxOnContractsCode : AnnuityAndAccountEventsQuery → Code
  | .code72 .. => .code72

theorem annualTaxOnContracts_every_paragraph (x : AnnuityAndAccountEventsQuery) :
    coveredRows (annualTaxOnContractsPlan x) (annualTaxOnContractsCode x).words ∧
    consequence ⟨annualTaxOnContractsCode x,some true,.annualTaxOnContracts x⟩ = .effect (.annualTaxOnContracts (decidePlan (annualTaxOnContractsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def individualPensionsAndRolloversCode : IndividualPensionsAndRolloversQuery → Code
  | .code408 .. => .code408
  | .code408A .. => .code408A

theorem individualPensionsAndRollovers_every_paragraph (x : IndividualPensionsAndRolloversQuery) :
    coveredRows (individualPensionsAndRolloversPlan x) (individualPensionsAndRolloversCode x).words ∧
    consequence ⟨individualPensionsAndRolloversCode x,some true,.individualPensionsAndRollovers x⟩ = .effect (.individualPensionsAndRollovers (decidePlan (individualPensionsAndRolloversPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .tax23701 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23701 (TaxLaw.EntityIncomeLaw.notifyLoss false .other false))
  | .tax23702 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23702 ⟨[⟨false,true⟩],true,false,true,false,false,false⟩)
  | .tax23703 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23703 (TaxLaw.EntityIncomeLaw.agClock 132))
  | .tax23703z5 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23703z5 (TaxLaw.EntityIncomeLaw.afterRescission true))
  | .tax23703z7 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23703z7 (TaxLaw.EntityIncomeLaw.creditReceipts 150001))
  | .tax23704 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23704 (TaxLaw.EntityIncomeLaw.cleanedSheets true))
  | .tax23704z4 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23704z4 ⟨true,true,true⟩)
  | .tax23704z5 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23704z5 (cityEfforts 37501))
  | .tax23704z6 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23704z6 ⟨true,true,false,false⟩)
  | .tax23705 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23705 (TaxLaw.EntityIncomeLaw.vebaNotice 350001))
  | .tax23740 => interpretationOf library nonprofitUseAndRecognitionCode nonprofitUseAndRecognitionPlan
      .nonprofitUseAndRecognition .nonprofitUseAndRecognition nonprofitUseAndRecognition_every_paragraph (.tax23740 ⟨true,false,false,true,500,900⟩)
  | .tax23707 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23707 (TaxLaw.EntityIncomeLaw.grantsOut 6 60))
  | .tax23708 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23708 ⟨TaxLaw.EntityIncomeLaw.disputedCharter,false,true⟩)
  | .tax23709 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23709 churchSupportHere)
  | .tax23712 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23712 (schoolAccountReport false))
  | .tax23731 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23731 (⟨2025,true,false,.businessTrust⟩,19000))
  | .tax23732 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23732 (saleByTwoShops false))
  | .tax23734 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23734 (TaxLaw.EntityIncomeLaw.businessEvent (.poleRental true true)))
  | .tax23735 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23735 (⟨2025,19871013,19871014,false⟩,TaxLaw.EntityIncomeLaw.outstanding true))
  | .tax23736 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23736 (TaxLaw.EntityIncomeLaw.religiousTrust true))
  | .tax23736z1 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23736z1 (TaxLaw.EntityIncomeLaw.relatedBond 25001,none))
  | .tax23737 => interpretationOf library charteredExemptUsesCode charteredExemptUsesPlan
      .charteredExemptUses .charteredExemptUses charteredExemptUses_every_paragraph (.tax23737 ⟨true,91000,90000,false,false,true⟩)
  | .tax17053z12 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax17053z12 (TaxLaw.StateCreditLaw.shipment true))
  | .tax23608 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax23608 (TaxLaw.StateCreditLaw.shipment true))
  | .tax17053z6 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax17053z6 ⟨true,[20040,4320],true⟩)
  | .tax23624 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax23624 ⟨true,[20040,4320],true⟩)
  | .tax17053z30 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax17053z30 (reservedLand false))
  | .tax23630 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax23630 (reservedLand false))
  | .tax17053z42 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax17053z42 (TaxLaw.ExpenseLaw.otherAid,80))
  | .tax23642 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax23642 (TaxLaw.ExpenseLaw.otherAid,80))
  | .tax17053z40 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax17053z40 (TaxLaw.StateCreditLaw.powerGrid 2025))
  | .tax23640 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax23640 (TaxLaw.StateCreditLaw.powerGrid 2025))
  | .tax17053z64 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax17053z64 (twentyWorkers 2100))
  | .tax23664 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax23664 (twentyWorkers 2100))
  | .tax17053z82 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax17053z82 ⟨2025,true,.fundsContingent,2500,true⟩)
  | .tax23682 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax23682 ⟨2025,true,.fundsContingent,2500,true⟩)
  | .tax17053z87 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax17053z87 campusAward)
  | .tax23687 => interpretationOf library localCreditCertificatesCode localCreditCertificatesPlan
      .localCreditCertificates .localCreditCertificates localCreditCertificates_every_paragraph (.tax23687 campusAward)
  | .tax17053z88z5 => interpretationOf library stateEmploymentAndTransferCode stateEmploymentAndTransferPlan
      .stateEmploymentAndTransfer .stateEmploymentAndTransfer stateEmploymentAndTransfer_every_paragraph (.tax17053z88z5 (TaxLaw.StateCreditLaw.foodMonth true false false))
  | .tax23688z5 => interpretationOf library stateEmploymentAndTransferCode stateEmploymentAndTransferPlan
      .stateEmploymentAndTransfer .stateEmploymentAndTransfer stateEmploymentAndTransfer_every_paragraph (.tax23688z5 (TaxLaw.StateCreditLaw.foodMonth true false false))
  | .tax17053z7 => interpretationOf library stateEmploymentAndTransferCode stateEmploymentAndTransferPlan
      .stateEmploymentAndTransfer .stateEmploymentAndTransfer stateEmploymentAndTransfer_every_paragraph (.tax17053z7 (historicEmployee 1993))
  | .tax23621 => interpretationOf library stateEmploymentAndTransferCode stateEmploymentAndTransferPlan
      .stateEmploymentAndTransfer .stateEmploymentAndTransfer stateEmploymentAndTransfer_every_paragraph (.tax23621 (historicEmployee 1993))
  | .tax17053z80 => interpretationOf library stateEmploymentAndTransferCode stateEmploymentAndTransferPlan
      .stateEmploymentAndTransfer .stateEmploymentAndTransfer stateEmploymentAndTransfer_every_paragraph (.tax17053z80 (TaxLaw.StateCreditLaw.oneWorker 60))
  | .tax23629 => interpretationOf library stateEmploymentAndTransferCode stateEmploymentAndTransferPlan
      .stateEmploymentAndTransfer .stateEmploymentAndTransfer stateEmploymentAndTransfer_every_paragraph (.tax23629 (TaxLaw.StateCreditLaw.oneWorker 60))
  | .tax17053z71 => interpretationOf library stateEmploymentAndTransferCode stateEmploymentAndTransferPlan
      .stateEmploymentAndTransfer .stateEmploymentAndTransfer stateEmploymentAndTransfer_every_paragraph (.tax17053z71 (priorShop 2025))
  | .tax23628 => interpretationOf library stateEmploymentAndTransferCode stateEmploymentAndTransferPlan
      .stateEmploymentAndTransfer .stateEmploymentAndTransfer stateEmploymentAndTransfer_every_paragraph (.tax23628 (priorShop 2025))
  | .tax23636 => interpretationOf library stateEmploymentAndTransferCode stateEmploymentAndTransferPlan
      .stateEmploymentAndTransfer .stateEmploymentAndTransfer stateEmploymentAndTransfer_every_paragraph (.tax23636 (creditForContractor 2025))
  | .tax23663 => interpretationOf library stateEmploymentAndTransferCode stateEmploymentAndTransferPlan
      .stateEmploymentAndTransfer .stateEmploymentAndTransfer stateEmploymentAndTransfer_every_paragraph (.tax23663 (oppositeYearAssignment 2025))
  | .tax23691 => interpretationOf library twoRestorationRoundsCode twoRestorationRoundsPlan
      .twoRestorationRounds .twoRestorationRounds twoRestorationRounds_every_paragraph (.tax23691 (rankedHistory false false))
  | .tax17053z91 => interpretationOf library twoRestorationRoundsCode twoRestorationRoundsPlan
      .twoRestorationRounds .twoRestorationRounds twoRestorationRounds_every_paragraph (.tax17053z91 (rankedHistory true false))
  | .tax23692 => interpretationOf library twoRestorationRoundsCode twoRestorationRoundsPlan
      .twoRestorationRounds .twoRestorationRounds twoRestorationRounds_every_paragraph (.tax23692 (rankedHistory false true))
  | .tax17053z92 => interpretationOf library twoRestorationRoundsCode twoRestorationRoundsPlan
      .twoRestorationRounds .twoRestorationRounds twoRestorationRounds_every_paragraph (.tax17053z92 (rankedHistory false true))
  | .tax17059z2 => interpretationOf library stateCompetesMilestonesCode stateCompetesMilestonesPlan
      .stateCompetesMilestones .stateCompetesMilestones stateCompetesMilestones_every_paragraph (.tax17059z2 (negotiatedJobs 30800000))
  | .tax23689 => interpretationOf library stateCompetesMilestonesCode stateCompetesMilestonesPlan
      .stateCompetesMilestones .stateCompetesMilestones stateCompetesMilestones_every_paragraph (.tax23689 (negotiatedJobs 30800000))
  | .tax23609 => interpretationOf library stateLabElectionCode stateLabElectionPlan
      .stateLabElection .stateLabElection stateLabElection_every_paragraph (.tax23609 (labElectionChange (some .simplified)))
  | .tax23626 => interpretationOf library areaEmploymentLimitCode areaEmploymentLimitPlan
      .areaEmploymentLimit .areaEmploymentLimit areaEmploymentLimit_every_paragraph (.tax23626 (lithiumHiringYear 450000))
  | .tax17053z73 => interpretationOf library areaEmploymentLimitCode areaEmploymentLimitPlan
      .areaEmploymentLimit .areaEmploymentLimit areaEmploymentLimit_every_paragraph (.tax17053z73 (lithiumHiringYear 450000))
  | .tax23610z5y20269314 => interpretationOf library basisAndHousingSalesCode basisAndHousingSalesPlan
      .basisAndHousingSales .basisAndHousingSales basisAndHousingSales_every_paragraph (.tax23610z5y20269314 (ownerClaimInCalifornia false true))
  | .tax23610z5y5 => interpretationOf library basisAndHousingSalesCode basisAndHousingSalesPlan
      .basisAndHousingSales .basisAndHousingSales basisAndHousingSales_every_paragraph (.tax23610z5y5 (ownerClaimInCalifornia true true))
  | .tax17058y20269313 => interpretationOf library basisAndHousingSalesCode basisAndHousingSalesPlan
      .basisAndHousingSales .basisAndHousingSales basisAndHousingSales_every_paragraph (.tax17058y20269313 (ownerClaimInCalifornia false false))
  | .tax17058y5 => interpretationOf library basisAndHousingSalesCode basisAndHousingSalesPlan
      .basisAndHousingSales .basisAndHousingSales basisAndHousingSales_every_paragraph (.tax17058y5 (ownerClaimInCalifornia true false))
  | .tax23696 => interpretationOf library designatedStudioClaimsCode designatedStudioClaimsPlan
      .designatedStudioClaims .designatedStudioClaims designatedStudioClaims_every_paragraph (.tax23696 (billForStudioLLC 1))
  | .tax23698z3 => interpretationOf library designatedStudioClaimsCode designatedStudioClaimsPlan
      .designatedStudioClaims .designatedStudioClaims designatedStudioClaims_every_paragraph (.tax23698z3 (displacedLocation true))
  | .tax17053z98z3 => interpretationOf library designatedStudioClaimsCode designatedStudioClaimsPlan
      .designatedStudioClaims .designatedStudioClaims designatedStudioClaims_every_paragraph (.tax17053z98z3 (displacedLocation true))
  | .tax23685 => interpretationOf library historicalFilmAwardsCode historicalFilmAwardsPlan
      .historicalFilmAwards .historicalFilmAwards historicalFilmAwards_every_paragraph (.tax23685 (ordinaryFilmProject .first))
  | .tax17053z85 => interpretationOf library historicalFilmAwardsCode historicalFilmAwardsPlan
      .historicalFilmAwards .historicalFilmAwards historicalFilmAwards_every_paragraph (.tax17053z85 (ordinaryFilmProject .first))
  | .tax23695 => interpretationOf library historicalFilmAwardsCode historicalFilmAwardsPlan
      .historicalFilmAwards .historicalFilmAwards historicalFilmAwards_every_paragraph (.tax23695 independentLateCarry)
  | .tax17053z95 => interpretationOf library historicalFilmAwardsCode historicalFilmAwardsPlan
      .historicalFilmAwards .historicalFilmAwards historicalFilmAwards_every_paragraph (.tax17053z95 independentLateCarry)
  | .tax23698 => interpretationOf library ordinaryAndStageCreditCode ordinaryAndStageCreditPlan
      .ordinaryAndStageCredit .ordinaryAndStageCredit ordinaryAndStageCredit_every_paragraph (.tax23698 (productionAtStudio 9000))
  | .tax17053z98 => interpretationOf library ordinaryAndStageCreditCode ordinaryAndStageCreditPlan
      .ordinaryAndStageCredit .ordinaryAndStageCredit ordinaryAndStageCredit_every_paragraph (.tax17053z98 (productionAtStudio 9000))
  | .tax23698z1 => interpretationOf library fourthFilmProgramCode fourthFilmProgramPlan
      .fourthFilmProgram .fourthFilmProgram fourthFilmProgram_every_paragraph (.tax23698z1 (reimbursePicture 2025))
  | .tax17053z98z1 => interpretationOf library fourthFilmProgramCode fourthFilmProgramPlan
      .fourthFilmProgram .fourthFilmProgram fourthFilmProgram_every_paragraph (.tax17053z98z1 (reimbursePicture 2025))
  | .tax23305c => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23305c (correctedCertificate true))
  | .tax23305e => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23305e 25)
  | .tax23701a => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701a ⟨2025,.aquatic,true,false,true⟩)
  | .tax23701d => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701d (TaxLaw.EntityIncomeLaw.amateurCase true false))
  | .tax23701f => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701f (true,true,⟨false,false,false⟩))
  | .tax23701h => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701h ⟨.disregardedLLC,true,true⟩)
  | .tax23701l => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701l ⟨false,true,true,true,false⟩)
  | .tax23701n => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701n ⟨false,true,true⟩)
  | .tax23701r => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701r segregatedReturns)
  | .tax23701s => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701s (grandfatheredFund 24))
  | .tax23701t => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701t (TaxLaw.EntityIncomeLaw.neighborhood false))
  | .tax23701u => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701u ⟨true,true,.city,true,⟨.civicCA,false,false,false⟩,true⟩)
  | .tax23701v => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701v (true,true))
  | .tax23701x => interpretationOf library stateSpecialBodiesCode stateSpecialBodiesPlan
      .stateSpecialBodies .stateSpecialBodies stateSpecialBodies_every_paragraph (.tax23701x ⟨.trust,true,true⟩)
  | .code421 => interpretationOf library statutoryEmployeeStockCode statutoryEmployeeStockPlan
      .statutoryEmployeeStock .statutoryEmployeeStock statutoryEmployeeStock_every_paragraph (.code421 estateExerciseOne)
  | .code422 => interpretationOf library statutoryEmployeeStockCode statutoryEmployeeStockPlan
      .statutoryEmployeeStock .statutoryEmployeeStock statutoryEmployeeStock_every_paragraph (.code422 (grantWithTerms 0))
  | .code423 => interpretationOf library statutoryEmployeeStockCode statutoryEmployeeStockPlan
      .statutoryEmployeeStock .statutoryEmployeeStock statutoryEmployeeStock_every_paragraph (.code423 (customerOptions false))
  | .code424 => interpretationOf library statutoryEmployeeStockCode statutoryEmployeeStockPlan
      .statutoryEmployeeStock .statutoryEmployeeStock statutoryEmployeeStock_every_paragraph (.code424 (renewalOfShares 39))
  | .code404A => interpretationOf library nonlocalPensionEmployeesCode nonlocalPensionEmployeesPlan
      .nonlocalPensionEmployees .nonlocalPensionEmployees nonlocalPensionEmployees_every_paragraph (.code404A expatriatePension)
  | .code406 => interpretationOf library nonlocalPensionEmployeesCode nonlocalPensionEmployeesPlan
      .nonlocalPensionEmployees .nonlocalPensionEmployees nonlocalPensionEmployees_every_paragraph (.code406 (TaxLaw.RetirementLaw.unitAt true 88))
  | .code407 => interpretationOf library nonlocalPensionEmployeesCode nonlocalPensionEmployeesPlan
      .nonlocalPensionEmployees .nonlocalPensionEmployees nonlocalPensionEmployees_every_paragraph (.code407 (TaxLaw.RetirementLaw.unitAt false 95))
  | .code409A => interpretationOf library deferralTaxYearCode deferralTaxYearPlan
      .deferralTaxYear .deferralTaxYear deferralTaxYear_every_paragraph (.code409A (TaxLaw.RetirementLaw.deferredOfficer 14))
  | .code457 => interpretationOf library deferralTaxYearCode deferralTaxYearPlan
      .deferralTaxYear .deferralTaxYear deferralTaxYear_every_paragraph (.code457 municipalPlan)
  | .code457A => interpretationOf library deferralTaxYearCode deferralTaxYearPlan
      .deferralTaxYear .deferralTaxYear deferralTaxYear_every_paragraph (.code457A (TaxLaw.RetirementLaw.overseasPay (some 2025)))
  | .code419 => interpretationOf library welfareFundingCostsCode welfareFundingCostsPlan
      .welfareFundingCosts .welfareFundingCosts welfareFundingCosts_every_paragraph (.code419 (welfareIllustration true))
  | .code419A => interpretationOf library welfareFundingCostsCode welfareFundingCostsPlan
      .welfareFundingCosts .welfareFundingCosts welfareFundingCosts_every_paragraph (.code419A (welfareIllustration false))
  | .code420 => interpretationOf library pensionFundsForMedicalCode pensionFundsForMedicalPlan
      .pensionFundsForMedical .pensionFundsForMedical pensionFundsForMedical_every_paragraph (.code420 (retirementMoved 0))
  | .code410 => interpretationOf library enrollingWorkersCode enrollingWorkersPlan
      .enrollingWorkers .enrollingWorkers enrollingWorkers_every_paragraph (.code410 (testingPensionCoverage 35))
  | .code414A => interpretationOf library enrollingWorkersCode enrollingWorkersPlan
      .enrollingWorkers .enrollingWorkers enrollingWorkers_every_paragraph (.code414A (lateAdopter401Plan false))
  | .code416 => interpretationOf library survivingParticipantCode survivingParticipantPlan
      .survivingParticipant .survivingParticipant survivingParticipant_every_paragraph (.code416 (keyGroupExample 1))
  | .code417 => interpretationOf library survivingParticipantCode survivingParticipantPlan
      .survivingParticipant .survivingParticipant survivingParticipant_every_paragraph (.code417 (retirementCash false))
  | .code411 => interpretationOf library vestingOfFundedBenefitCode vestingOfFundedBenefitPlan
      .vestingOfFundedBenefit .vestingOfFundedBenefit vestingOfFundedBenefit_every_paragraph (.code411 (pensionWithNewSchedule true))
  | .code412 => interpretationOf library employerPensionResponsibilityCode employerPensionResponsibilityPlan
      .employerPensionResponsibility .employerPensionResponsibility employerPensionResponsibility_every_paragraph (.code412 groupReliefExample)
  | .code413 => interpretationOf library employerPensionResponsibilityCode employerPensionResponsibilityPlan
      .employerPensionResponsibility .employerPensionResponsibility employerPensionResponsibility_every_paragraph (.code413 (newSharedPlan true))
  | .code415 => interpretationOf library maximumCombinedBenefitsCode maximumCombinedBenefitsPlan
      .maximumCombinedBenefits .maximumCombinedBenefits maximumCombinedBenefits_every_paragraph (.code415 highPayLimitYear)
  | .code418E => interpretationOf library insufficientPensionAssetsCode insufficientPensionAssetsPlan
      .insufficientPensionAssets .insufficientPensionAssets insufficientPensionAssets_every_paragraph (.code418E (resourcesAvailableAtEnd 250000))
  | .code436 => interpretationOf library insufficientPensionAssetsCode insufficientPensionAssetsPlan
      .insufficientPensionAssets .insufficientPensionAssets insufficientPensionAssets_every_paragraph (.code436 (lateActuary 4))
  | .code431 => interpretationOf library fundingOfCollectivePensionsCode fundingOfCollectivePensionsPlan
      .fundingOfCollectivePensions .fundingOfCollectivePensions fundingOfCollectivePensions_every_paragraph (.code431 unionFundingExample)
  | .code433 => interpretationOf library fundingOfCollectivePensionsCode fundingOfCollectivePensionsPlan
      .fundingOfCollectivePensions .fundingOfCollectivePensions fundingOfCollectivePensions_every_paragraph (.code433 (charitableRestoration 799999))
  | .code430 => interpretationOf library targetOfSingleSponsorCode targetOfSingleSponsorPlan
      .targetOfSingleSponsor .targetOfSingleSponsor targetOfSingleSponsor_every_paragraph (.code430 recentFundings)
  | .code432 => interpretationOf library progressInBargainedRecoveryCode progressInBargainedRecoveryPlan
      .progressInBargainedRecovery .progressInBargainedRecovery progressInBargainedRecovery_every_paragraph (.code432 (specialUnion false))
  | .code409 => interpretationOf library participantStockSafeguardsCode participantStockSafeguardsPlan
      .participantStockSafeguards .participantStockSafeguards participantStockSafeguards_every_paragraph (.code409 (workerAllocationYear 501))
  | .code404 => interpretationOf library sponsorsEmployeePlansCode sponsorsEmployeePlansPlan
      .sponsorsEmployeePlans .sponsorsEmployeePlans sponsorsEmployeePlans_every_paragraph (.code404 (mixedPension 6001))
  | .code72 => interpretationOf library annualTaxOnContractsCode annualTaxOnContractsPlan
      .annualTaxOnContracts .annualTaxOnContracts annualTaxOnContracts_every_paragraph (.code72 contractsAtRetirement)
  | .code408 => interpretationOf library individualPensionsAndRolloversCode individualPensionsAndRolloversPlan
      .individualPensionsAndRollovers .individualPensionsAndRollovers individualPensionsAndRollovers_every_paragraph (.code408 ordinaryPensionTransfers)
  | .code408A => interpretationOf library individualPensionsAndRolloversCode individualPensionsAndRolloversPlan
      .individualPensionsAndRollovers .individualPensionsAndRollovers individualPensionsAndRollovers_every_paragraph (.code408A (incomeAboveRothLimit 31000))

def catalog : List Code := [
  .tax23701, .tax23702, .tax23703, .tax23703z5, .tax23703z7,
  .tax23704, .tax23704z4, .tax23704z5, .tax23704z6, .tax23705,
  .tax23740, .tax23707, .tax23708, .tax23709, .tax23712,
  .tax23731, .tax23732, .tax23734, .tax23735, .tax23736,
  .tax23736z1, .tax23737, .tax17053z12, .tax23608, .tax17053z6,
  .tax23624, .tax17053z30, .tax23630, .tax17053z42, .tax23642,
  .tax17053z40, .tax23640, .tax17053z64, .tax23664, .tax17053z82,
  .tax23682, .tax17053z87, .tax23687, .tax17053z88z5, .tax23688z5,
  .tax17053z7, .tax23621, .tax17053z80, .tax23629, .tax17053z71,
  .tax23628, .tax23636, .tax23663, .tax23691, .tax17053z91,
  .tax23692, .tax17053z92, .tax17059z2, .tax23689, .tax23609,
  .tax23626, .tax17053z73, .tax23610z5y20269314, .tax23610z5y5, .tax17058y20269313,
  .tax17058y5, .tax23696, .tax23698z3, .tax17053z98z3, .tax23685,
  .tax17053z85, .tax23695, .tax17053z95, .tax23698, .tax17053z98,
  .tax23698z1, .tax17053z98z1, .tax23305c, .tax23305e, .tax23701a,
  .tax23701d, .tax23701f, .tax23701h, .tax23701l, .tax23701n,
  .tax23701r, .tax23701s, .tax23701t, .tax23701u, .tax23701v,
  .tax23701x, .code421, .code422, .code423, .code424,
  .code404A, .code406, .code407, .code409A, .code457,
  .code457A, .code419, .code419A, .code420, .code410,
  .code414A, .code416, .code417, .code411, .code412,
  .code413, .code415, .code418E, .code436, .code431,
  .code433, .code430, .code432, .code409, .code404,
  .code72, .code408, .code408A]
end TaxLaw.CorporateEarningsNonprofitUseAndRecognitionLaw
