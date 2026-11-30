import TaxLaw.IncomeDeductionsYearsAndMethodsRules
namespace TaxLaw.IncomeDeductionsYearsAndMethodsLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def yearsAndMethodsCode : YearAndTimingEntry → Code
  | .sec17551 .. => .sec17551
  | .sec17552 .. => .sec17552
  | .sec17559 .. => .sec17559
  | .sec17560 .. => .sec17560
  | .sec17560_5 .. => .sec17560_5
  | .sec17565 .. => .sec17565
  | .secUS_5 .. => .secUS_5
  | .secUS_12 .. => .secUS_12
  | .secUS_15 .. => .secUS_15
  | .secUS_269A .. => .secUS_269A
  | .secUS_441 .. => .secUS_441
  | .secUS_443 .. => .secUS_443

theorem yearsAndMethods_every_paragraph (x : YearAndTimingEntry) :
    coveredRows (selectRuleForPeriod x) (yearsAndMethodsCode x).words ∧
    consequence ⟨yearsAndMethodsCode x,some true,.yearsAndMethods x⟩ = .effect (.yearsAndMethods (decidePlan (selectRuleForPeriod x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def childAccountActivityCode : ChildAccountEvent → Code
  | .sec17509_5 .. => .sec17509_5
  | .secUS_530A .. => .secUS_530A
  | .secUS_6434 .. => .secUS_6434
  | .secUS_128 .. => .secUS_128
  | .secUS_139J .. => .secUS_139J

theorem childAccountActivity_every_paragraph (x : ChildAccountEvent) :
    coveredRows (childAccountPlan x) (childAccountActivityCode x).words ∧
    consequence ⟨childAccountActivityCode x,some true,.childAccountActivity x⟩ = .effect (.childAccountActivity (decidePlan (childAccountPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def planParticipantStateCode : RetirementOfResident → Code
  | .sec17501 .. => .sec17501
  | .sec17501_5 .. => .sec17501_5
  | .sec17501_7 .. => .sec17501_7
  | .sec17501_8 .. => .sec17501_8
  | .sec17504 .. => .sec17504
  | .sec17507 .. => .sec17507
  | .sec17508_2 .. => .sec17508_2

theorem planParticipantState_every_paragraph (x : RetirementOfResident) :
    coveredRows (residentRetirementPlan x) (planParticipantStateCode x).words ∧
    consequence ⟨planParticipantStateCode x,some true,.planParticipantState x⟩ = .effect (.planParticipantState (decidePlan (residentRetirementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def benefitTransactionCode : BenefitTransaction → Code
  | .secUS_503 .. => .secUS_503
  | .sec17635 .. => .sec17635
  | .sec17637 .. => .sec17637
  | .sec17639 .. => .sec17639
  | .sec17640 .. => .sec17640
  | .sec17651 .. => .sec17651
  | .secUS_511 .. => .secUS_511

theorem benefitTransaction_every_paragraph (x : BenefitTransaction) :
    coveredRows (benefitTransactionPlan x) (benefitTransactionCode x).words ∧
    consequence ⟨benefitTransactionCode x,some true,.benefitTransaction x⟩ = .effect (.benefitTransaction (decidePlan (benefitTransactionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ownershipReturnCode : OwnersReport → Code
  | .secUS_66 .. => .secUS_66
  | .sec18410_2 .. => .sec18410_2
  | .sec18510 .. => .sec18510
  | .sec18534 .. => .sec18534
  | .sec18631 .. => .sec18631
  | .sec18642 .. => .sec18642

theorem ownershipReturn_every_paragraph (x : OwnersReport) :
    coveredRows (ownersReturnPlan x) (ownershipReturnCode x).words ∧
    consequence ⟨ownershipReturnCode x,some true,.ownershipReturn x⟩ = .effect (.ownershipReturn (decidePlan (ownersReturnPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localWithholdingCode : StateWithholding → Code
  | .sec18662 .. => .sec18662
  | .sec18666 .. => .sec18666
  | .sec18668 .. => .sec18668

theorem localWithholding_every_paragraph (x : StateWithholding) :
    coveredRows (stateRemittancePlan x) (localWithholdingCode x).words ∧
    consequence ⟨localWithholdingCode x,some true,.localWithholding x⟩ = .effect (.localWithholding (decidePlan (stateRemittancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def workingCreditsCode : CreditsInIndustry → Code
  | .sec17052_12 .. => .sec17052_12
  | .sec17053_75 .. => .sec17053_75
  | .sec17053_99 .. => .sec17053_99

theorem workingCredits_every_paragraph (x : CreditsInIndustry) :
    coveredRows (industryPlan x) (workingCreditsCode x).words ∧
    consequence ⟨workingCreditsCode x,some true,.workingCredits x⟩ = .effect (.workingCredits (decidePlan (industryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def publicGiftsCode : GiftLimitsInState → Code
  | .sec17250_1 .. => .sec17250_1
  | .sec17275_4 .. => .sec17275_4
  | .sec17275_5 .. => .sec17275_5
  | .sec17275_6 .. => .sec17275_6

theorem publicGifts_every_paragraph (x : GiftLimitsInState) :
    coveredRows (stateGiftPlan x) (publicGiftsCode x).words ∧
    consequence ⟨publicGiftsCode x,some true,.publicGifts x⟩ = .effect (.publicGifts (decidePlan (stateGiftPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def ownerAMTCode : PersonalP → Code
  | .sec17062 .. => .sec17062

theorem ownerAMT_every_paragraph (x : PersonalP) :
    coveredRows (californiaPPlan x) (ownerAMTCode x).words ∧
    consequence ⟨ownerAMTCode x,some true,.ownerAMT x⟩ = .effect (.ownerAMT (decidePlan (californiaPPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def itemizerCapCode : HighBracketsClaim → Code
  | .secUS_68 .. => .secUS_68

theorem itemizerCap_every_paragraph (x : HighBracketsClaim) :
    coveredRows (overallClaimPlan x) (itemizerCapCode x).words ∧
    consequence ⟨itemizerCapCode x,some true,.itemizerCap x⟩ = .effect (.itemizerCap (decidePlan (overallClaimPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def donationRulesCode : FederalGiving → Code
  | .secUS_170 .. => .secUS_170

theorem donationRules_every_paragraph (x : FederalGiving) :
    coveredRows (federalGiftsPlan x) (donationRulesCode x).words ∧
    consequence ⟨donationRulesCode x,some true,.donationRules x⟩ = .effect (.donationRules (decidePlan (federalGiftsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def minimumLedgerCode : PersonalMinimumLedger → Code
  | .secUS_53 .. => .secUS_53
  | .secUS_55 .. => .secUS_55
  | .secUS_56 .. => .secUS_56
  | .secUS_57 .. => .secUS_57
  | .secUS_58 .. => .secUS_58

theorem minimumLedger_every_paragraph (x : PersonalMinimumLedger) :
    coveredRows (minimumLedgerPlan x) (minimumLedgerCode x).words ∧
    consequence ⟨minimumLedgerCode x,some true,.minimumLedger x⟩ = .effect (.minimumLedger (decidePlan (minimumLedgerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def bookMinimumCode : MinimumCorporateTests → Code
  | .secUS_56A .. => .secUS_56A
  | .secUS_59 .. => .secUS_59
  | .secUS_59A .. => .secUS_59A

theorem bookMinimum_every_paragraph (x : MinimumCorporateTests) :
    coveredRows (corporateBooksPlan x) (bookMinimumCode x).words ∧
    consequence ⟨bookMinimumCode x,some true,.bookMinimum x⟩ = .effect (.bookMinimum (decidePlan (corporateBooksPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def filingBaseCode : GrossAndTaxableIncome → Code
  | .secUS_61 .. => .secUS_61
  | .secUS_62 .. => .secUS_62
  | .secUS_63 .. => .secUS_63
  | .secUS_67 .. => .secUS_67
  | .secUS_151 .. => .secUS_151
  | .secUS_152 .. => .secUS_152
  | .secUS_153 .. => .secUS_153

theorem filingBase_every_paragraph (x : GrossAndTaxableIncome) :
    coveredRows (federalDeductionPlan x) (filingBaseCode x).words ∧
    consequence ⟨filingBaseCode x,some true,.filingBase x⟩ = .effect (.filingBase (decidePlan (federalDeductionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxableTransfersCode : TaxOnReceipts → Code
  | .secUS_73 .. => .secUS_73
  | .secUS_74 .. => .secUS_74
  | .secUS_75 .. => .secUS_75
  | .secUS_77 .. => .secUS_77
  | .secUS_80 .. => .secUS_80
  | .secUS_83 .. => .secUS_83
  | .secUS_85 .. => .secUS_85
  | .secUS_87 .. => .secUS_87
  | .secUS_90 .. => .secUS_90
  | .secUS_91 .. => .secUS_91

theorem taxableTransfers_every_paragraph (x : TaxOnReceipts) :
    coveredRows (taxableTransfersPlan x) (taxableTransfersCode x).words ∧
    consequence ⟨taxableTransfersCode x,some true,.taxableTransfers x⟩ = .effect (.taxableTransfers (decidePlan (taxableTransfersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def disasterLedgerCode : DisasterLossAndLoan → Code
  | .secUS_165 .. => .secUS_165
  | .secUS_166 .. => .secUS_166

theorem disasterLedger_every_paragraph (x : DisasterLossAndLoan) :
    coveredRows (disasterLedgerPlan x) (disasterLedgerCode x).words ∧
    consequence ⟨disasterLedgerCode x,some true,.disasterLedger x⟩ = .effect (.disasterLedger (decidePlan (disasterLedgerPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def insurancePaymentsCode : InsuranceClausesFacts → Code
  | .secUS_101 .. => .secUS_101

theorem insurancePayments_every_paragraph (x : InsuranceClausesFacts) :
    coveredRows (insurancePaymentsPlan x) (insurancePaymentsCode x).words ∧
    consequence ⟨insurancePaymentsCode x,some true,.insurancePayments x⟩ = .effect (.insurancePayments (decidePlan (insurancePaymentsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def settlementRolesCode : ReceiptsAndExclusionClausesFacts → Code
  | .secUS_102 .. => .secUS_102
  | .secUS_103 .. => .secUS_103
  | .secUS_104 .. => .secUS_104
  | .secUS_110 .. => .secUS_110
  | .secUS_111 .. => .secUS_111
  | .secUS_115 .. => .secUS_115
  | .secUS_118 .. => .secUS_118
  | .secUS_130 .. => .secUS_130
  | .secUS_131 .. => .secUS_131

theorem settlementRoles_every_paragraph (x : ReceiptsAndExclusionClausesFacts) :
    coveredRows (settlementRolesPlan x) (settlementRolesCode x).words ∧
    consequence ⟨settlementRolesCode x,some true,.settlementRoles x⟩ = .effect (.settlementRoles (decidePlan (settlementRolesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def employerBenefitsCode : NoncashPayrollClausesFacts → Code
  | .secUS_105 .. => .secUS_105
  | .secUS_106 .. => .secUS_106
  | .secUS_119 .. => .secUS_119
  | .secUS_125 .. => .secUS_125
  | .secUS_132 .. => .secUS_132

theorem employerBenefits_every_paragraph (x : NoncashPayrollClausesFacts) :
    coveredRows (employerBenefitsPlan x) (employerBenefitsCode x).words ∧
    consequence ⟨employerBenefitsCode x,some true,.employerBenefits x⟩ = .effect (.employerBenefits (decidePlan (employerBenefitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def otherBenefitsCode : PublicAndIndividualBenefitsFacts → Code
  | .secUS_126 .. => .secUS_126
  | .secUS_135 .. => .secUS_135
  | .secUS_136 .. => .secUS_136
  | .secUS_138 .. => .secUS_138
  | .secUS_139D .. => .secUS_139D
  | .secUS_139E .. => .secUS_139E
  | .secUS_139G .. => .secUS_139G
  | .secUS_139L .. => .secUS_139L
  | .secUS_140 .. => .secUS_140

theorem otherBenefits_every_paragraph (x : PublicAndIndividualBenefitsFacts) :
    coveredRows (otherBenefitsPlan x) (otherBenefitsCode x).words ∧
    consequence ⟨otherBenefitsCode x,some true,.otherBenefits x⟩ = .effect (.otherBenefits (decidePlan (otherBenefitsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dischargeLedgersCode : ForgivenPrincipalAndAttributesFacts → Code
  | .secUS_108 .. => .secUS_108

theorem dischargeLedgers_every_paragraph (x : ForgivenPrincipalAndAttributesFacts) :
    coveredRows (dischargeLedgersPlan x) (dischargeLedgersCode x).words ∧
    consequence ⟨dischargeLedgersCode x,some true,.dischargeLedgers x⟩ = .effect (.dischargeLedgers (decidePlan (dischargeLedgersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deductionsByOutlayCode : TradeOrHealthLimitsFacts → Code
  | .secUS_162 .. => .secUS_162
  | .secUS_213 .. => .secUS_213

theorem deductionsByOutlay_every_paragraph (x : TradeOrHealthLimitsFacts) :
    coveredRows (deductionsByOutlayPlan x) (deductionsByOutlayCode x).words ∧
    consequence ⟨deductionsByOutlayCode x,some true,.deductionsByOutlay x⟩ = .effect (.deductionsByOutlay (decidePlan (deductionsByOutlayPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def yearlyInterestCode : InterestDeductionClausesFacts → Code
  | .secUS_163 .. => .secUS_163

theorem yearlyInterest_every_paragraph (x : InterestDeductionClausesFacts) :
    coveredRows (yearlyInterestPlan x) (yearlyInterestCode x).words ∧
    consequence ⟨yearlyInterestCode x,some true,.yearlyInterest x⟩ = .effect (.yearlyInterest (decidePlan (yearlyInterestPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def statutoryRecoveryCode : CapitalRecoveryClausesFacts → Code
  | .secUS_167 .. => .secUS_167
  | .secUS_168 .. => .secUS_168

theorem statutoryRecovery_every_paragraph (x : CapitalRecoveryClausesFacts) :
    coveredRows (statutoryRecoveryPlan x) (statutoryRecoveryCode x).words ∧
    consequence ⟨statutoryRecoveryCode x,some true,.statutoryRecovery x⟩ = .effect (.statutoryRecovery (decidePlan (statutoryRecoveryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def electedRecoveryCode : ExpenseElectionsByYearFacts → Code
  | .secUS_171 .. => .secUS_171
  | .secUS_173 .. => .secUS_173
  | .secUS_175 .. => .secUS_175
  | .secUS_180 .. => .secUS_180
  | .secUS_190 .. => .secUS_190
  | .secUS_193 .. => .secUS_193
  | .secUS_194 .. => .secUS_194
  | .secUS_195 .. => .secUS_195
  | .secUS_198 .. => .secUS_198

theorem electedRecovery_every_paragraph (x : ExpenseElectionsByYearFacts) :
    coveredRows (electedRecoveryPlan x) (electedRecoveryCode x).words ∧
    consequence ⟨electedRecoveryCode x,some true,.electedRecovery x⟩ = .effect (.electedRecovery (decidePlan (electedRecoveryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def netOperatingByYearCode : TradeLossAndShareClausesFacts → Code
  | .secUS_172 .. => .secUS_172
  | .secUS_199A .. => .secUS_199A

theorem netOperatingByYear_every_paragraph (x : TradeLossAndShareClausesFacts) :
    coveredRows (netOperatingByYearPlan x) (netOperatingByYearCode x).words ∧
    consequence ⟨netOperatingByYearCode x,some true,.netOperatingByYear x⟩ = .effect (.netOperatingByYear (decidePlan (netOperatingByYearPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .sec17551 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.sec17551 ((.deferral457,false,⟨2024,30000,22000,8000,true⟩)))
  | .sec17552 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.sec17552 (({TaxLaw.AnnualTaxLaw.jeopardyReturn with months := 8},TaxLaw.AnnualTaxLaw.personal2025 true)))
  | .sec17559 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.sec17559 (⟨⟨1997,1,1⟩,⟨1997,4,1⟩,true,true,13500⟩))
  | .sec17560 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.sec17560 ((⟨1990,1991,1991,-6001⟩,⟨true,true,420,830⟩)))
  | .sec17560_5 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.sec17560_5 (capitalAtWork))
  | .sec17565 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.sec17565 (TaxLaw.AnnualTaxLaw.jeopardyReturn))
  | .secUS_5 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.secUS_5 (.restoredClaimOfRight))
  | .secUS_12 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.secUS_12 (.foreignCorporateWithholding))
  | .secUS_15 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.secUS_15 (TaxLaw.AccountingYear.transitionExample false))
  | .secUS_269A => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.secUS_269A (⟨true,1001,true,true,true,true⟩))
  | .secUS_441 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.secUS_441 (.services (TaxLaw.AccountingYear.startUp 11)))
  | .secUS_443 => interpretationOf library yearsAndMethodsCode selectRuleForPeriod
      .yearsAndMethods .yearsAndMethods yearsAndMethods_every_paragraph (.secUS_443 (periodRefund false))
  | .sec17509_5 => interpretationOf library childAccountActivityCode childAccountPlan
      .childAccountActivity .childAccountActivity childAccountActivity_every_paragraph (.sec17509_5 (excessDistribution))
  | .secUS_530A => interpretationOf library childAccountActivityCode childAccountPlan
      .childAccountActivity .childAccountActivity childAccountActivity_every_paragraph (.secUS_530A (lateMinor 5025))
  | .secUS_6434 => interpretationOf library childAccountActivityCode childAccountPlan
      .childAccountActivity .childAccountActivity childAccountActivity_every_paragraph (.secUS_6434 (⟨TaxLaw.ProtectedLaw.filingDay 14,false⟩))
  | .secUS_128 => interpretationOf library childAccountActivityCode childAccountPlan
      .childAccountActivity .childAccountActivity childAccountActivity_every_paragraph (.secUS_128 (employerCheck530 2750))
  | .secUS_139J => interpretationOf library childAccountActivityCode childAccountPlan
      .childAccountActivity .childAccountActivity childAccountActivity_every_paragraph (.secUS_139J (TaxLaw.ProtectedLaw.district 5000))
  | .sec17501 => interpretationOf library planParticipantStateCode residentRetirementPlan
      .planParticipantState .planParticipantState planParticipantState_every_paragraph (.sec17501 (⟨2025,true,false,23500,16500,true,some (TaxLaw.ExclusionLaw.toRoth 6)⟩))
  | .sec17501_5 => interpretationOf library planParticipantStateCode residentRetirementPlan
      .planParticipantState .planParticipantState planParticipantState_every_paragraph (.sec17501_5 (TaxLaw.RetirementLaw.coveredAfter false))
  | .sec17501_7 => interpretationOf library planParticipantStateCode residentRetirementPlan
      .planParticipantState .planParticipantState planParticipantState_every_paragraph (.sec17501_7 (TaxLaw.RetirementLaw.coveredAfter true))
  | .sec17501_8 => interpretationOf library planParticipantStateCode residentRetirementPlan
      .planParticipantState .planParticipantState planParticipantState_every_paragraph (.sec17501_8 (stateCatchup 60))
  | .sec17504 => interpretationOf library planParticipantStateCode residentRetirementPlan
      .planParticipantState .planParticipantState planParticipantState_every_paragraph (.sec17504 (inheritedChoice .averageOnly))
  | .sec17507 => interpretationOf library planParticipantStateCode residentRetirementPlan
      .planParticipantState .planParticipantState planParticipantState_every_paragraph (.sec17507 (⟨2025,true,false,true,110,0,830,true,TaxLaw.RetirementLaw.oldAccount .ira,true⟩))
  | .sec17508_2 => interpretationOf library planParticipantStateCode residentRetirementPlan
      .planParticipantState .planParticipantState planParticipantState_every_paragraph (.sec17508_2 ((2025,.property,TaxLaw.RetirementLaw.withAssets)))
  | .secUS_503 => interpretationOf library benefitTransactionCode benefitTransactionPlan
      .benefitTransaction .benefitTransaction benefitTransaction_every_paragraph (.secUS_503 (employerTest503 2))
  | .sec17635 => interpretationOf library benefitTransactionCode benefitTransactionPlan
      .benefitTransaction .benefitTransaction benefitTransaction_every_paragraph (.sec17635 (TaxLaw.FiduciaryLaw.pensionNotice 2024))
  | .sec17637 => interpretationOf library benefitTransactionCode benefitTransactionPlan
      .benefitTransaction .benefitTransaction benefitTransaction_every_paragraph (.sec17637 (employerTest503 2))
  | .sec17639 => interpretationOf library benefitTransactionCode benefitTransactionPlan
      .benefitTransaction .benefitTransaction benefitTransaction_every_paragraph (.sec17639 (TaxLaw.FiduciaryLaw.pensionNotice 2023))
  | .sec17640 => interpretationOf library benefitTransactionCode benefitTransactionPlan
      .benefitTransaction .benefitTransaction benefitTransaction_every_paragraph (.sec17640 (employerTest503 3))
  | .sec17651 => interpretationOf library benefitTransactionCode benefitTransactionPlan
      .benefitTransaction .benefitTransaction benefitTransaction_every_paragraph (.sec17651 (⟨true,true,false,75000,83000⟩))
  | .secUS_511 => interpretationOf library benefitTransactionCode benefitTransactionPlan
      .benefitTransaction .benefitTransaction benefitTransaction_every_paragraph (.secUS_511 ((⟨true,true,false,false,false,false,false,false⟩,75000)))
  | .secUS_66 => interpretationOf library ownershipReturnCode ownersReturnPlan
      .ownershipReturn .ownershipReturn ownershipReturn_every_paragraph (.secUS_66 ((TaxLaw.ReceiptsLaw.wages66 true,omittedCommunityShare)))
  | .sec18410_2 => interpretationOf library ownershipReturnCode ownersReturnPlan
      .ownershipReturn .ownershipReturn ownershipReturn_every_paragraph (.sec18410_2 (TaxLaw.StateCreditLaw.meeting true))
  | .sec18510 => interpretationOf library ownershipReturnCode ownersReturnPlan
      .ownershipReturn .ownershipReturn ownershipReturn_every_paragraph (.sec18510 (exampleUseTaxLine))
  | .sec18534 => interpretationOf library ownershipReturnCode ownersReturnPlan
      .ownershipReturn .ownershipReturn ownershipReturn_every_paragraph (.sec18534 (omittedCommunityShare))
  | .sec18631 => interpretationOf library ownershipReturnCode ownersReturnPlan
      .ownershipReturn .ownershipReturn ownershipReturn_every_paragraph (.sec18631 (realtyInformation true))
  | .sec18642 => interpretationOf library ownershipReturnCode ownersReturnPlan
      .ownershipReturn .ownershipReturn ownershipReturn_every_paragraph (.sec18642 ((true,TaxLaw.AnnualTaxLaw.requested 61)))
  | .sec18662 => interpretationOf library localWithholdingCode stateRemittancePlan
      .localWithholding .localWithholding localWithholding_every_paragraph (.sec18662 ((splitLandPayment 20001,⟨true,true,none,false,false,true,false⟩)))
  | .sec18666 => interpretationOf library localWithholdingCode stateRemittancePlan
      .localWithholding .localWithholding localWithholding_every_paragraph (.sec18666 (TaxLaw.Withheld.transferredShare false))
  | .sec18668 => interpretationOf library localWithholdingCode stateRemittancePlan
      .localWithholding .localWithholding localWithholding_every_paragraph (.sec18668 (realtyShortfall))
  | .sec17052_12 => interpretationOf library workingCreditsCode industryPlan
      .workingCredits .workingCredits workingCredits_every_paragraph (.sec17052_12 (labIndividual (some .simplified)))
  | .sec17053_75 => interpretationOf library workingCreditsCode industryPlan
      .workingCredits .workingCredits workingCredits_every_paragraph (.sec17053_75 ((TaxLaw.StateCreditLaw.duesExample .ordinary false, ⟨2026,true,620,0⟩)))
  | .sec17053_99 => interpretationOf library workingCreditsCode industryPlan
      .workingCredits .workingCredits workingCredits_every_paragraph (.sec17053_99 ((true,TaxLaw.StateCreditLaw.buildingWork true false)))
  | .sec17250_1 => interpretationOf library publicGiftsCode stateGiftPlan
      .publicGifts .publicGifts publicGifts_every_paragraph (.sec17250_1 (TaxLaw.AnnualTaxLaw.publicGift))
  | .sec17275_4 => interpretationOf library publicGiftsCode stateGiftPlan
      .publicGifts .publicGifts publicGifts_every_paragraph (.sec17275_4 (TaxLaw.AnnualTaxLaw.specifiedSchool false))
  | .sec17275_5 => interpretationOf library publicGiftsCode stateGiftPlan
      .publicGifts .publicGifts publicGifts_every_paragraph (.sec17275_5 (giftProofExample))
  | .sec17275_6 => interpretationOf library publicGiftsCode stateGiftPlan
      .publicGifts .publicGifts publicGifts_every_paragraph (.sec17275_6 ((TaxLaw.Charity.landSample true,TaxLaw.AnnualTaxLaw.deedAt 24)))
  | .sec17062 => interpretationOf library ownerAMTCode californiaPPlan
      .ownerAMT .ownerAMT ownerAMT_every_paragraph (.sec17062 (statePExample 0))
  | .secUS_68 => interpretationOf library itemizerCapCode overallClaimPlan
      .itemizerCap .itemizerCap itemizerCap_every_paragraph (.secUS_68 (⟨2026,.single,true,915000,85000⟩))
  | .secUS_170 => interpretationOf library donationRulesCode federalGiftsPlan
      .donationRules .donationRules donationRules_every_paragraph (.secUS_170 (advisorAnalysis true))
  | .secUS_53 => interpretationOf library minimumLedgerCode minimumLedgerPlan
      .minimumLedger .minimumLedger minimumLedger_every_paragraph (.secUS_53 (saleCredit26))
  | .secUS_55 => interpretationOf library minimumLedgerCode minimumLedgerPlan
      .minimumLedger .minimumLedger minimumLedger_every_paragraph (.secUS_55 (stockExercise55 2025))
  | .secUS_56 => interpretationOf library minimumLedgerCode minimumLedgerPlan
      .minimumLedger .minimumLedger minimumLedger_every_paragraph (.secUS_56 (allowance56))
  | .secUS_57 => interpretationOf library minimumLedgerCode minimumLedgerPlan
      .minimumLedger .minimumLedger minimumLedger_every_paragraph (.secUS_57 (septemberPreference 27))
  | .secUS_58 => interpretationOf library minimumLedgerCode minimumLedgerPlan
      .minimumLedger .minimumLedger minimumLedger_every_paragraph (.secUS_58 (lastHarvest58 true))
  | .secUS_56A => interpretationOf library bookMinimumCode corporateBooksPlan
      .bookMinimum .bookMinimum bookMinimum_every_paragraph (.secUS_56A (corporateWells 2026))
  | .secUS_59 => interpretationOf library bookMinimumCode corporateBooksPlan
      .bookMinimum .bookMinimum bookMinimum_every_paragraph (.secUS_59 (basketChecks59))
  | .secUS_59A => interpretationOf library bookMinimumCode corporateBooksPlan
      .bookMinimum .bookMinimum bookMinimum_every_paragraph (.secUS_59A (paymentsAtLimit 2026))
  | .secUS_61 => interpretationOf library filingBaseCode federalDeductionPlan
      .filingBase .filingBase filingBase_every_paragraph (.secUS_61 (receiptsAndExclusions))
  | .secUS_62 => interpretationOf library filingBaseCode federalDeductionPlan
      .filingBase .filingBase filingBase_every_paragraph (.secUS_62 (preschoolYear 2026))
  | .secUS_63 => interpretationOf library filingBaseCode federalDeductionPlan
      .filingBase .filingBase filingBase_every_paragraph (.secUS_63 (ageAndGiving 2026))
  | .secUS_67 => interpretationOf library filingBaseCode federalDeductionPlan
      .filingBase .filingBase filingBase_every_paragraph (.secUS_67 (workInSchool67))
  | .secUS_151 => interpretationOf library filingBaseCode federalDeductionPlan
      .filingBase .filingBase filingBase_every_paragraph (.secUS_151 (ageAndGiving 2025))
  | .secUS_152 => interpretationOf library filingBaseCode federalDeductionPlan
      .filingBase .filingBase filingBase_every_paragraph (.secUS_152 (parentAtLimit 2026 5299))
  | .secUS_153 => interpretationOf library filingBaseCode federalDeductionPlan
      .filingBase .filingBase filingBase_every_paragraph (.secUS_153 (ageAndGiving 2025))
  | .secUS_73 => interpretationOf library taxableTransfersCode taxableTransfersPlan
      .taxableTransfers .taxableTransfers taxableTransfers_every_paragraph (.secUS_73 (TaxLaw.ReceiptsLaw.singer))
  | .secUS_74 => interpretationOf library taxableTransfersCode taxableTransfersPlan
      .taxableTransfers .taxableTransfers taxableTransfers_every_paragraph (.secUS_74 ({facts := TaxLaw.ReceiptsLaw.medal false}))
  | .secUS_75 => interpretationOf library taxableTransfersCode taxableTransfersPlan
      .taxableTransfers .taxableTransfers taxableTransfers_every_paragraph (.secUS_75 ({obligation := TaxLaw.ReceiptsLaw.bondSale 30}))
  | .secUS_77 => interpretationOf library taxableTransfersCode taxableTransfersPlan
      .taxableTransfers .taxableTransfers taxableTransfers_every_paragraph (.secUS_77 (TaxLaw.ReceiptsLaw.repayCCC false))
  | .secUS_80 => interpretationOf library taxableTransfersCode taxableTransfersPlan
      .taxableTransfers .taxableTransfers taxableTransfers_every_paragraph (.secUS_80 (TaxLaw.ReceiptsLaw.securities false))
  | .secUS_83 => interpretationOf library taxableTransfersCode taxableTransfersPlan
      .taxableTransfers .taxableTransfers taxableTransfers_every_paragraph (.secUS_83 (founderConditions 30))
  | .secUS_85 => interpretationOf library taxableTransfersCode taxableTransfersPlan
      .taxableTransfers .taxableTransfers taxableTransfers_every_paragraph (.secUS_85 (TaxLaw.ReceiptsLaw.benefit85 2020 149999))
  | .secUS_87 => interpretationOf library taxableTransfersCode taxableTransfersPlan
      .taxableTransfers .taxableTransfers taxableTransfers_every_paragraph (.secUS_87 (⟨3100,1500,20⟩))
  | .secUS_90 => interpretationOf library taxableTransfersCode taxableTransfersPlan
      .taxableTransfers .taxableTransfers taxableTransfers_every_paragraph (.secUS_90 (TaxLaw.ReceiptsLaw.irrigationYear 2025))
  | .secUS_91 => interpretationOf library taxableTransfersCode taxableTransfersPlan
      .taxableTransfers .taxableTransfers taxableTransfers_every_paragraph (.secUS_91 (TaxLaw.ReceiptsLaw.branch 11009))
  | .secUS_165 => interpretationOf library disasterLedgerCode disasterLedgerPlan
      .disasterLedger .disasterLedger disasterLedger_every_paragraph (.secUS_165 (lossProof165))
  | .secUS_166 => interpretationOf library disasterLedgerCode disasterLedgerPlan
      .disasterLedger .disasterLedger disasterLedger_every_paragraph (.secUS_166 (⟨TaxLaw.DamageLaw.friendNote true,false,false⟩))
  | .secUS_101 => interpretationOf library insurancePaymentsCode insurancePaymentsPlan
      .insurancePayments .insurancePayments insurancePayments_every_paragraph (.secUS_101 (lifeAndLiving))
  | .secUS_102 => interpretationOf library settlementRolesCode settlementRolesPlan
      .settlementRoles .settlementRoles settlementRoles_every_paragraph (.secUS_102 (⟨true,false,8000,500⟩))
  | .secUS_103 => interpretationOf library settlementRolesCode settlementRolesPlan
      .settlementRoles .settlementRoles settlementRoles_every_paragraph (.secUS_103 (ProtectedLaw.terminal false))
  | .secUS_104 => interpretationOf library settlementRolesCode settlementRolesPlan
      .settlementRoles .settlementRoles settlementRoles_every_paragraph (.secUS_104 (distress104 900))
  | .secUS_110 => interpretationOf library settlementRolesCode settlementRolesPlan
      .settlementRoles .settlementRoles settlementRoles_every_paragraph (.secUS_110 ((⟨180,180,true,true,true,50000,48000⟩,⟨true,true,true,true,true,true,true,true⟩)))
  | .secUS_111 => interpretationOf library settlementRolesCode settlementRolesPlan
      .settlementRoles .settlementRoles settlementRoles_every_paragraph (.secUS_111 (⟨ProtectedLaw.carryEnd 2025,false,false,false,true,false,0⟩))
  | .secUS_115 => interpretationOf library settlementRolesCode settlementRolesPlan
      .settlementRoles .settlementRoles settlementRoles_every_paragraph (.secUS_115 (⟨true,true,false,46000⟩))
  | .secUS_118 => interpretationOf library settlementRolesCode settlementRolesPlan
      .settlementRoles .settlementRoles settlementRoles_every_paragraph (.secUS_118 ((ProtectedLaw.pipes 8000,⟨true,true,true,.spent,1096,1095⟩)))
  | .secUS_130 => interpretationOf library settlementRolesCode settlementRolesPlan
      .settlementRoles .settlementRoles settlementRoles_every_paragraph (.secUS_130 (ProtectedLaw.fundDay 2))
  | .secUS_131 => interpretationOf library settlementRolesCode settlementRolesPlan
      .settlementRoles .settlementRoles settlementRoles_every_paragraph (.secUS_131 (elevenCareCases))
  | .secUS_105 => interpretationOf library employerBenefitsCode employerBenefitsPlan
      .employerBenefits .employerBenefits employerBenefits_every_paragraph (.secUS_105 (medicalSample105))
  | .secUS_106 => interpretationOf library employerBenefitsCode employerBenefitsPlan
      .employerBenefits .employerBenefits employerBenefits_every_paragraph (.secUS_106 (premiumSample106))
  | .secUS_119 => interpretationOf library employerBenefitsCode employerBenefitsPlan
      .employerBenefits .employerBenefits employerBenefits_every_paragraph (.secUS_119 (⟨ExclusionLaw.onsite 6,ExclusionLaw.campSite 10,ExclusionLaw.campusRent⟩))
  | .secUS_125 => interpretationOf library employerBenefitsCode employerBenefitsPlan
      .employerBenefits .employerBenefits employerBenefits_every_paragraph (.secUS_125 (elected125 25001))
  | .secUS_132 => interpretationOf library employerBenefitsCode employerBenefitsPlan
      .employerBenefits .employerBenefits employerBenefits_every_paragraph (.secUS_132 (employeeBenefits132))
  | .secUS_126 => interpretationOf library otherBenefitsCode otherBenefitsPlan
      .otherBenefits .otherBenefits otherBenefits_every_paragraph (.secUS_126 (⟨.waterBank,8000,6500,1000,true,500⟩))
  | .secUS_135 => interpretationOf library otherBenefitsCode otherBenefitsPlan
      .otherBenefits .otherBenefits otherBenefits_every_paragraph (.secUS_135 (bondAtYear 2026))
  | .secUS_136 => interpretationOf library otherBenefitsCode otherBenefitsPlan
      .otherBenefits .otherBenefits otherBenefits_every_paragraph (.secUS_136 (⟨true,true,false,2900⟩))
  | .secUS_138 => interpretationOf library otherBenefitsCode otherBenefitsPlan
      .otherBenefits .otherBenefits otherBenefits_every_paragraph (.secUS_138 (⟨⟨true,true,true,true,true,2025,3200⟩,ProtectedLaw.memberOfPlan false,false⟩))
  | .secUS_139D => interpretationOf library otherBenefitsCode otherBenefitsPlan
      .otherBenefits .otherBenefits otherBenefits_every_paragraph (.secUS_139D (⟨.tribalPlan,true,true,900,300⟩))
  | .secUS_139E => interpretationOf library otherBenefitsCode otherBenefitsPlan
      .otherBenefits .otherBenefits otherBenefits_every_paragraph (.secUS_139E (ProtectedLaw.honor true))
  | .secUS_139G => interpretationOf library otherBenefitsCode otherBenefitsPlan
      .otherBenefits .otherBenefits otherBenefits_every_paragraph (.secUS_139G (tribalPayment))
  | .secUS_139L => interpretationOf library otherBenefitsCode otherBenefitsPlan
      .otherBenefits .otherBenefits otherBenefits_every_paragraph (.secUS_139L (newPrincipal139L 800000))
  | .secUS_140 => interpretationOf library otherBenefitsCode otherBenefitsPlan
      .otherBenefits .otherBenefits otherBenefits_every_paragraph (.secUS_140 (.medalPension))
  | .secUS_108 => interpretationOf library dischargeLedgersCode dischargeLedgersPlan
      .dischargeLedgers .dischargeLedgers dischargeLedgers_every_paragraph (.secUS_108 (forgiven108))
  | .secUS_162 => interpretationOf library deductionsByOutlayCode deductionsByOutlayPlan
      .deductionsByOutlay .deductionsByOutlay deductionsByOutlay_every_paragraph (.secUS_162 (annualCosts162))
  | .secUS_213 => interpretationOf library deductionsByOutlayCode deductionsByOutlayPlan
      .deductionsByOutlay .deductionsByOutlay deductionsByOutlay_every_paragraph (.secUS_213 (estateAndMedical true))
  | .secUS_163 => interpretationOf library yearlyInterestCode yearlyInterestPlan
      .yearlyInterest .yearlyInterest yearlyInterest_every_paragraph (.secUS_163 (classifiedInterest))
  | .secUS_167 => interpretationOf library statutoryRecoveryCode statutoryRecoveryPlan
      .statutoryRecovery .statutoryRecovery statutoryRecovery_every_paragraph (.secUS_167 (assetOwner))
  | .secUS_168 => interpretationOf library statutoryRecoveryCode statutoryRecoveryPlan
      .statutoryRecovery .statutoryRecovery statutoryRecovery_every_paragraph (.secUS_168 (seventhYearMachine 19))
  | .secUS_171 => interpretationOf library electedRecoveryCode electedRecoveryPlan
      .electedRecovery .electedRecovery electedRecovery_every_paragraph (.secUS_171 (taxablePremium))
  | .secUS_173 => interpretationOf library electedRecoveryCode electedRecoveryPlan
      .electedRecovery .electedRecovery electedRecovery_every_paragraph (.secUS_173 (TaxLaw.MinimumLaw.printedCirculation false))
  | .secUS_175 => interpretationOf library electedRecoveryCode electedRecoveryPlan
      .electedRecovery .electedRecovery electedRecovery_every_paragraph (.secUS_175 (districtCharge 900))
  | .secUS_180 => interpretationOf library electedRecoveryCode electedRecoveryPlan
      .electedRecovery .electedRecovery electedRecovery_every_paragraph (.secUS_180 (TaxLaw.ExpenseLaw.liming true))
  | .secUS_190 => interpretationOf library electedRecoveryCode electedRecoveryPlan
      .electedRecovery .electedRecovery electedRecovery_every_paragraph (.secUS_190 (TaxLaw.ExpenseLaw.renovate 1000))
  | .secUS_193 => interpretationOf library electedRecoveryCode electedRecoveryPlan
      .electedRecovery .electedRecovery electedRecovery_every_paragraph (.secUS_193 (TaxLaw.MinimumLaw.valueShown (some 200)))
  | .secUS_194 => interpretationOf library electedRecoveryCode electedRecoveryPlan
      .electedRecovery .electedRecovery electedRecovery_every_paragraph (.secUS_194 (seedlingsExample))
  | .secUS_195 => interpretationOf library electedRecoveryCode electedRecoveryPlan
      .electedRecovery .electedRecovery electedRecovery_every_paragraph (.secUS_195 (TaxLaw.CompanyGroupLaw.boughtInJuly none))
  | .secUS_198 => interpretationOf library electedRecoveryCode electedRecoveryPlan
      .electedRecovery .electedRecovery electedRecovery_every_paragraph (.secUS_198 (remediationExample))
  | .secUS_172 => interpretationOf library netOperatingByYearCode netOperatingByYearPlan
      .netOperatingByYear .netOperatingByYear netOperatingByYear_every_paragraph (.secUS_172 (operatingLossExample))
  | .secUS_199A => interpretationOf library netOperatingByYearCode netOperatingByYearPlan
      .netOperatingByYear .netOperatingByYear netOperatingByYear_every_paragraph (.secUS_199A (activeOwner199))

def catalog : List Code := [
  .sec17551, .sec17552, .sec17559, .sec17560, .sec17560_5,
  .sec17565, .secUS_5, .secUS_12, .secUS_15, .secUS_269A,
  .secUS_441, .secUS_443, .sec17509_5, .secUS_530A, .secUS_6434,
  .secUS_128, .secUS_139J, .sec17501, .sec17501_5, .sec17501_7,
  .sec17501_8, .sec17504, .sec17507, .sec17508_2, .secUS_503,
  .sec17635, .sec17637, .sec17639, .sec17640, .sec17651,
  .secUS_511, .secUS_66, .sec18410_2, .sec18510, .sec18534,
  .sec18631, .sec18642, .sec18662, .sec18666, .sec18668,
  .sec17052_12, .sec17053_75, .sec17053_99, .sec17250_1, .sec17275_4,
  .sec17275_5, .sec17275_6, .sec17062, .secUS_68, .secUS_170,
  .secUS_53, .secUS_55, .secUS_56, .secUS_57, .secUS_58,
  .secUS_56A, .secUS_59, .secUS_59A, .secUS_61, .secUS_62,
  .secUS_63, .secUS_67, .secUS_151, .secUS_152, .secUS_153,
  .secUS_73, .secUS_74, .secUS_75, .secUS_77, .secUS_80,
  .secUS_83, .secUS_85, .secUS_87, .secUS_90, .secUS_91,
  .secUS_165, .secUS_166, .secUS_101, .secUS_102, .secUS_103,
  .secUS_104, .secUS_110, .secUS_111, .secUS_115, .secUS_118,
  .secUS_130, .secUS_131, .secUS_105, .secUS_106, .secUS_119,
  .secUS_125, .secUS_132, .secUS_126, .secUS_135, .secUS_136,
  .secUS_138, .secUS_139D, .secUS_139E, .secUS_139G, .secUS_139L,
  .secUS_140, .secUS_108, .secUS_162, .secUS_213, .secUS_163,
  .secUS_167, .secUS_168, .secUS_171, .secUS_173, .secUS_175,
  .secUS_180, .secUS_190, .secUS_193, .secUS_194, .secUS_195,
  .secUS_198, .secUS_172, .secUS_199A]
end TaxLaw.IncomeDeductionsYearsAndMethodsLaw
