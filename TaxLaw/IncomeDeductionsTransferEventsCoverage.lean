import TaxLaw.IncomeDeductionsTransferEventsRules
namespace TaxLaw.IncomeDeductionsTransferEventsLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def transferEventsCode : TransferEvents → Code
  | .sec18031_5 .. => .sec18031_5
  | .sec18036 .. => .sec18036
  | .sec18039 .. => .sec18039
  | .sec18042 .. => .sec18042
  | .sec18171 .. => .sec18171
  | .sec18171_5 .. => .sec18171_5
  | .sec18178 .. => .sec18178
  | .secUS_1031 .. => .secUS_1031
  | .secUS_1032 .. => .secUS_1032
  | .secUS_1035 .. => .secUS_1035
  | .secUS_1036 .. => .secUS_1036
  | .secUS_1037 .. => .secUS_1037
  | .secUS_1052 .. => .secUS_1052

theorem transferEvents_every_paragraph (x : TransferEvents) :
    coveredRows (transferUnderAct x) (transferEventsCode x).words ∧
    consequence ⟨transferEventsCode x,some true,.transferEvents x⟩ = .effect (.transferEvents (decidePlan (transferUnderAct x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def annualUnitsCode : AnnualHouseholds → Code
  | .sec17054 .. => .sec17054
  | .sec17054_1 .. => .sec17054_1
  | .sec17054_5 .. => .sec17054_5
  | .sec17054_7 .. => .sec17054_7
  | .sec17055 .. => .sec17055
  | .sec17061 .. => .sec17061
  | .sec17072 .. => .sec17072
  | .sec17073 .. => .sec17073
  | .sec17073_5 .. => .sec17073_5
  | .sec17077 .. => .sec17077

theorem annualUnits_every_paragraph (x : AnnualHouseholds) :
    coveredRows (yearOfHousehold x) (annualUnitsCode x).words ∧
    consequence ⟨annualUnitsCode x,some true,.annualUnits x⟩ = .effect (.annualUnits (decidePlan (yearOfHousehold x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateWorkerCode : StateBenefitQuestions → Code
  | .sec17052 .. => .sec17052
  | .sec17052_1 .. => .sec17052_1
  | .sec17052_2 .. => .sec17052_2

theorem stateWorker_every_paragraph (x : StateBenefitQuestions) :
    coveredRows (stateWorkingHousehold x) (stateWorkerCode x).words ∧
    consequence ⟨stateWorkerCode x,some true,.stateWorker x⟩ = .effect (.stateWorker (decidePlan (stateWorkingHousehold x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def creditTurnCode : CreditYearQuery → Code
  | .sec17039 .. => .sec17039
  | .sec17039_2 .. => .sec17039_2
  | .sec17052_10 .. => .sec17052_10
  | .sec17052_11 .. => .sec17052_11
  | .sec17053_5 .. => .sec17053_5

theorem creditTurn_every_paragraph (x : CreditYearQuery) :
    coveredRows (creditsAtTheirTurn x) (creditTurnCode x).words ∧
    consequence ⟨creditTurnCode x,some true,.creditTurn x⟩ = .effect (.creditTurn (decidePlan (creditsAtTheirTurn x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def compensatedCode : CompensationFacts → Code
  | .sec17131_1 .. => .sec17131_1
  | .sec17131_2 .. => .sec17131_2
  | .sec17155 .. => .sec17155
  | .sec17147_7 .. => .sec17147_7
  | .secUS_139F .. => .secUS_139F
  | .secUS_107 .. => .secUS_107
  | .secUS_122 .. => .secUS_122
  | .secUS_139B .. => .secUS_139B
  | .secUS_139C .. => .secUS_139C
  | .sec17156_2 .. => .sec17156_2
  | .sec17156 .. => .sec17156
  | .sec17131_4 .. => .sec17131_4
  | .sec17131_7 .. => .sec17131_7
  | .sec17131_12 .. => .sec17131_12
  | .sec17131_15 .. => .sec17131_15
  | .sec17131_21 .. => .sec17131_21
  | .sec17131_22 .. => .sec17131_22
  | .sec17132_3 .. => .sec17132_3
  | .sec17132_4 .. => .sec17132_4
  | .sec17132_5 .. => .sec17132_5
  | .sec17132_8 .. => .sec17132_8
  | .sec17132_9 .. => .sec17132_9
  | .sec17132_10 .. => .sec17132_10
  | .sec17132_11 .. => .sec17132_11
  | .sec17138 .. => .sec17138
  | .sec17141_5 .. => .sec17141_5

theorem compensated_every_paragraph (x : CompensationFacts) :
    coveredRows (publicExclusions x) (compensatedCode x).words ∧
    consequence ⟨compensatedCode x,some true,.compensated x⟩ = .effect (.compensated (decidePlan (publicExclusions x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def householdReceiptsCode : FamilyInclusion → Code
  | .secUS_1341 .. => .secUS_1341
  | .sec17049 .. => .sec17049
  | .sec17052_6 .. => .sec17052_6
  | .sec17052_25 .. => .sec17052_25
  | .sec17082 .. => .sec17082
  | .sec17085 .. => .sec17085
  | .sec17085_7 .. => .sec17085_7
  | .secUS_86 .. => .secUS_86
  | .sec17087 .. => .sec17087
  | .sec17087_5 .. => .sec17087_5
  | .sec17088 .. => .sec17088
  | .sec17091 .. => .sec17091

theorem householdReceipts_every_paragraph (x : FamilyInclusion) :
    coveredRows (familyReceipts x) (householdReceiptsCode x).words ∧
    consequence ⟨householdReceiptsCode x,some true,.householdReceipts x⟩ = .effect (.householdReceipts (decidePlan (familyReceipts x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incidentRowsCode : NonwageClaims → Code
  | .secUS_123 .. => .secUS_123
  | .secUS_139 .. => .secUS_139
  | .secUS_139M .. => .secUS_139M
  | .sec17138_8 .. => .sec17138_8
  | .sec17139_2 .. => .sec17139_2
  | .sec17139_3 .. => .sec17139_3
  | .sec17140_5 .. => .sec17140_5
  | .sec17142_5 .. => .sec17142_5
  | .secUS_112 .. => .secUS_112
  | .secUS_134 .. => .secUS_134
  | .sec17144 .. => .sec17144
  | .sec17144_5 .. => .sec17144_5
  | .sec17144_8 .. => .sec17144_8
  | .sec17145 .. => .sec17145

theorem incidentRows_every_paragraph (x : NonwageClaims) :
    coveredRows (claimsByYear x) (incidentRowsCode x).words ∧
    consequence ⟨incidentRowsCode x,some true,.incidentRows x⟩ = .effect (.incidentRows (decidePlan (claimsByYear x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def educationAndDwellingCode : TrainingAndResidence → Code
  | .sec17149 .. => .sec17149
  | .sec17151 .. => .sec17151
  | .secUS_127 .. => .secUS_127
  | .secUS_117 .. => .secUS_117
  | .secUS_84 .. => .secUS_84
  | .secUS_121 .. => .secUS_121
  | .sec17152 .. => .sec17152

theorem educationAndDwelling_every_paragraph (x : TrainingAndResidence) :
    coveredRows (benefitsAtHome x) (educationAndDwellingCode x).words ∧
    consequence ⟨educationAndDwellingCode x,some true,.educationAndDwelling x⟩ = .effect (.educationAndDwelling (decidePlan (benefitsAtHome x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def individualExpenseBasesCode : StateDeductions → Code
  | .sec17201_3 .. => .sec17201_3
  | .sec17203 .. => .sec17203
  | .sec17204 .. => .sec17204
  | .sec17206 .. => .sec17206
  | .sec17207_14 .. => .sec17207_14
  | .sec17208_1 .. => .sec17208_1
  | .sec17209 .. => .sec17209
  | .sec17215 .. => .sec17215
  | .sec17225 .. => .sec17225
  | .sec17260 .. => .sec17260
  | .sec17270 .. => .sec17270
  | .sec17271 .. => .sec17271
  | .sec17275 .. => .sec17275

theorem individualExpenseBases_every_paragraph (x : StateDeductions) :
    coveredRows (stateExpensePlan x) (individualExpenseBasesCode x).words ∧
    consequence ⟨individualExpenseBasesCode x,some true,.individualExpenseBases x⟩ = .effect (.individualExpenseBases (decidePlan (stateExpensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def incomeAcrossPeriodsCode : DeductibleInPeriod → Code
  | .sec17276_21 .. => .sec17276_21
  | .sec17276_23 .. => .sec17276_23
  | .sec17276_24 .. => .sec17276_24
  | .sec17280 .. => .sec17280
  | .sec17301_3 .. => .sec17301_3
  | .sec17302 .. => .sec17302
  | .sec17307 .. => .sec17307

theorem incomeAcrossPeriods_every_paragraph (x : DeductibleInPeriod) :
    coveredRows (allocateByPeriod x) (incomeAcrossPeriodsCode x).words ∧
    consequence ⟨incomeAcrossPeriodsCode x,some true,.incomeAcrossPeriods x⟩ = .effect (.incomeAcrossPeriods (decidePlan (allocateByPeriod x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def basisRecoveryYearsCode : DepreciationClaim → Code
  | .sec17250 .. => .sec17250
  | .sec17250_5 .. => .sec17250_5
  | .sec17255 .. => .sec17255
  | .secUS_169 .. => .secUS_169
  | .secUS_179 .. => .secUS_179

theorem basisRecoveryYears_every_paragraph (x : DepreciationClaim) :
    coveredRows (assetYearPlan x) (basisRecoveryYearsCode x).words ∧
    consequence ⟨basisRecoveryYearsCode x,some true,.basisRecoveryYears x⟩ = .effect (.basisRecoveryYears (decidePlan (assetYearPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .sec18031_5 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.sec18031_5 (ExchangeGainLaw.below 2025))
  | .sec18036 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.sec18036 (.explorationFormer17689 500 700))
  | .sec18039 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.sec18039 (⟨.state1954,17751,19560101,19560201,800⟩))
  | .sec18042 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.sec18042 (employeeSYear 2028))
  | .sec18171 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.sec18171 ((19830101,"IRC167k")))
  | .sec18171_5 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.sec18171_5 (19690724))
  | .sec18178 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.sec18178 (AssetCharacterLaw.maturity true))
  | .secUS_1031 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.secUS_1031 (.initial (ExchangeGainLaw.realEstate 15) ExchangeGainLaw.taylor 50000 false))
  | .secUS_1032 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.secUS_1032 ((.moneyOrProperty,true)))
  | .secUS_1035 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.secUS_1035 (ExchangeGainLaw.careContract))
  | .secUS_1036 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.secUS_1036 (ExchangeGainLaw.preferred false))
  | .secUS_1037 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.secUS_1037 (⟨true,⟨800,100,650⟩,true,false,500,400,300⟩))
  | .secUS_1052 => interpretationOf library transferEventsCode transferUnderAct
      .transferEvents .transferEvents transferEvents_every_paragraph (.secUS_1052 (⟨.act1939,18,19510101,19510930,1300⟩))
  | .sec17054 => interpretationOf library annualUnitsCode yearOfHousehold
      .annualUnits .annualUnits annualUnits_every_paragraph (.sec17054 (⟨splitThreshold 1,(2025,false,.ineligibleAlternative true)⟩))
  | .sec17054_1 => interpretationOf library annualUnitsCode yearOfHousehold
      .annualUnits .annualUnits annualUnits_every_paragraph (.sec17054_1 (splitThreshold 1))
  | .sec17054_5 => interpretationOf library annualUnitsCode yearOfHousehold
      .annualUnits .annualUnits annualUnits_every_paragraph (.sec17054_5 ((ParentLaw.parallelHomes 219,2025)))
  | .sec17054_7 => interpretationOf library annualUnitsCode yearOfHousehold
      .annualUnits .annualUnits annualUnits_every_paragraph (.sec17054_7 (⟨66,97000,88000,2023,2024⟩))
  | .sec17055 => interpretationOf library annualUnitsCode yearOfHousehold
      .annualUnits .annualUnits annualUnits_every_paragraph (.sec17055 (⟨.normal,1526,250000,500000⟩))
  | .sec17061 => interpretationOf library annualUnitsCode yearOfHousehold
      .annualUnits .annualUnits annualUnits_every_paragraph (.sec17061 (⟨1200,700,false,false⟩))
  | .sec17072 => interpretationOf library annualUnitsCode yearOfHousehold
      .annualUnits .annualUnits annualUnits_every_paragraph (.sec17072 (ParentLaw.classroomCosts))
  | .sec17073 => interpretationOf library annualUnitsCode yearOfHousehold
      .annualUnits .annualUnits annualUnits_every_paragraph (.sec17073 ((ParentLaw.ordinaryItems .hoh 98000,true)))
  | .sec17073_5 => interpretationOf library annualUnitsCode yearOfHousehold
      .annualUnits .annualUnits annualUnits_every_paragraph (.sec17073_5 (ParentLaw.standardInput .hoh))
  | .sec17077 => interpretationOf library annualUnitsCode yearOfHousehold
      .annualUnits .annualUnits annualUnits_every_paragraph (.sec17077 (⟨.hoh,408310,20000,19500⟩))
  | .sec17052 => interpretationOf library stateWorkerCode stateWorkingHousehold
      .stateWorker .stateWorker stateWorker_every_paragraph (.sec17052 (earnedWithSavings 4814))
  | .sec17052_1 => interpretationOf library stateWorkerCode stateWorkingHousehold
      .stateWorker .stateWorker stateWorker_every_paragraph (.sec17052_1 (workingFamily 0))
  | .sec17052_2 => interpretationOf library stateWorkerCode stateWorkingHousehold
      .stateWorker .stateWorker stateWorker_every_paragraph (.sec17052_2 (earnedWithSavings 4814))
  | .sec17039 => interpretationOf library creditTurnCode creditsAtTheirTurn
      .creditTurn .creditTurn creditTurn_every_paragraph (.sec17039 (electionStep 2025 "17052.10"))
  | .sec17039_2 => interpretationOf library creditTurnCode creditsAtTheirTurn
      .creditTurn .creditTurn creditTurn_every_paragraph (.sec17039_2 (recentBusiness 3000))
  | .sec17052_10 => interpretationOf library creditTurnCode creditsAtTheirTurn
      .creditTurn .creditTurn creditTurn_every_paragraph (.sec17052_10 ({(lateMember 2025) with annual := TaxLaw.MembersLaw.yearWith false 2025}))
  | .sec17052_11 => interpretationOf library creditTurnCode creditsAtTheirTurn
      .creditTurn .creditTurn creditTurn_every_paragraph (.sec17052_11 (lateMember 2026))
  | .sec17053_5 => interpretationOf library creditTurnCode creditsAtTheirTurn
      .creditTurn .creditTurn creditTurn_every_paragraph (.sec17053_5 (tenantProposal (some true)))
  | .sec17131_1 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17131_1 (recoveredArtwork .wartimeLostAsset))
  | .sec17131_2 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17131_2 (award1918))
  | .sec17155 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17155 (recoveredArtwork .settledRecovery))
  | .sec17147_7 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17147_7 (⟨true,true,false,10000⟩))
  | .secUS_139F => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.secUS_139F (⟨.victim,true,true,false,true,true,true,60000⟩))
  | .secUS_107 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.secUS_107 (⟨true,0,6000,4500,3800⟩))
  | .secUS_122 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.secUS_122 (⟨true,950,650,4000,2000,5500⟩))
  | .secUS_139B => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.secUS_139B (TaxLaw.ProtectedLaw.rescuer139B 4))
  | .secUS_139C => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.secUS_139C (TaxLaw.ProtectedLaw.officer139C 2027))
  | .sec17156_2 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17156_2 (TaxLaw.ProtectedLaw.officer139C 2027))
  | .sec17156 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17156 ((aided .californiaAB110of1999).amount))
  | .sec17131_4 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17131_4 ((3000,300)))
  | .sec17131_7 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17131_7 (⟨2025,true,true,37500⟩))
  | .sec17131_12 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17131_12 ((aided .guaranteedPilotWic18997).amount))
  | .sec17131_15 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17131_15 ((aided .wic8161).amount))
  | .sec17131_21 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17131_21 (aided .college32527a3G))
  | .sec17131_22 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17131_22 (aided .postsecondaryCAA314Or277))
  | .sec17132_3 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17132_3 (aided .transfer6418))
  | .sec17132_4 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17132_4 (⟨2025,true,true,250000⟩))
  | .sec17132_5 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17132_5 (.employer (TaxLaw.Proceeds.employer 2)))
  | .sec17132_8 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17132_8 ((aided .virginiaTechFromHokieMemorial).amount))
  | .sec17132_9 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17132_9 (⟨2025,.mfj,250000,.uniform .noaaCommissioned true,38000⟩))
  | .sec17132_10 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17132_10 (survivorClaim 0))
  | .sec17132_11 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17132_11 ((2018,.contingent1087ee,25000)))
  | .sec17138 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17138 (TaxLaw.ExclusionLaw.fixture 1600))
  | .sec17141_5 => interpretationOf library compensatedCode publicExclusions
      .compensated .compensated compensated_every_paragraph (.sec17141_5 ((aided .HOPEdepositAndReturns).amount))
  | .secUS_1341 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.secUS_1341 (returnedAward false))
  | .sec17049 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.sec17049 (returnedAward true))
  | .sec17052_6 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.sec17052_6 (returningParent 183))
  | .sec17052_25 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.sec17052_25 (decreeYear 2025))
  | .sec17082 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.sec17082 ((TaxLaw.Listed.beneficiary 89999).portion))
  | .sec17085 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.sec17085 (noticeAccount false))
  | .sec17085_7 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.sec17085_7 (noticeAccount true))
  | .secUS_86 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.secUS_86 (backpaySSA true))
  | .sec17087 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.sec17087 (backpaySSA true))
  | .sec17087_5 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.sec17087_5 (.after1371f))
  | .sec17088 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.sec17088 (.exempt852b5))
  | .sec17091 => interpretationOf library householdReceiptsCode familyReceipts
      .householdReceipts .householdReceipts householdReceipts_every_paragraph (.sec17091 (TaxLaw.ReceiptsLaw.paysUnder 2019))
  | .secUS_123 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.secUS_123 (⟨true,false,true,true,2400,4700,3000⟩))
  | .secUS_139 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.secUS_139 (⟨TaxLaw.ExclusionLaw.householdLoss,true,false⟩))
  | .secUS_139M => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.secUS_139M (recoveryPaid 2028 ⟨2026,12,31⟩))
  | .sec17138_8 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.sec17138_8 (defendHome))
  | .sec17139_2 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.sec17139_2 (localSettlement false))
  | .sec17139_3 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.sec17139_3 (localSettlement true))
  | .sec17140_5 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.sec17140_5 ((⟨true,false,true,false,31000,88000,true,170,81,true,710⟩,true,false)))
  | .sec17142_5 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.sec17142_5 (⟨7508,false,true,true,true⟩))
  | .secUS_112 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.secUS_112 (serviceSalary .commissioned))
  | .secUS_134 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.secUS_134 (⟨true,850,.fixed19860909 true 650 100,true,true,false,false⟩))
  | .sec17144 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.sec17144 (separateCredits))
  | .sec17144_5 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.sec17144_5 (principalRelief 2008 false))
  | .sec17144_8 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.sec17144_8 (⟨TaxLaw.ExclusionLaw.privateRelief 2025,8000,[5000,8000],none⟩))
  | .sec17145 => interpretationOf library incidentRowsCode claimsByYear
      .incidentRows .incidentRows incidentRows_every_paragraph (.sec17145 (halfDividend 50000))
  | .sec17149 => interpretationOf library educationAndDwellingCode benefitsAtHome
      .educationAndDwelling .educationAndDwelling educationAndDwelling_every_paragraph (.sec17149 (groupCommute 250))
  | .sec17151 => interpretationOf library educationAndDwellingCode benefitsAtHome
      .educationAndDwelling .educationAndDwelling educationAndDwelling_every_paragraph (.sec17151 (loanAndCourse 2025 4000))
  | .secUS_127 => interpretationOf library educationAndDwellingCode benefitsAtHome
      .educationAndDwelling .educationAndDwelling educationAndDwelling_every_paragraph (.secUS_127 (loanAndCourse 2025 4000))
  | .secUS_117 => interpretationOf library educationAndDwellingCode benefitsAtHome
      .educationAndDwelling .educationAndDwelling educationAndDwelling_every_paragraph (.secUS_117 (⟨TaxLaw.ExclusionLaw.serviceAward .workCollege,TaxLaw.ExclusionLaw.assistantship true,true⟩))
  | .secUS_84 => interpretationOf library educationAndDwellingCode benefitsAtHome
      .educationAndDwelling .educationAndDwelling educationAndDwelling_every_paragraph (.secUS_84 (TaxLaw.ReceiptsLaw.politicalDay 52000))
  | .secUS_121 => interpretationOf library educationAndDwellingCode benefitsAtHome
      .educationAndDwelling .educationAndDwelling educationAndDwelling_every_paragraph (.secUS_121 (peaceReturn 6))
  | .sec17152 => interpretationOf library educationAndDwellingCode benefitsAtHome
      .educationAndDwelling .educationAndDwelling educationAndDwelling_every_paragraph (.sec17152 (peaceReturn 5))
  | .sec17201_3 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17201_3 (TaxLaw.ReceiptsLaw.paysUnder 2019))
  | .sec17203 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17203 (⟨.coverage162l,true,2025,2025,65000⟩))
  | .sec17204 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17204 ((.limitation165h5,TaxLaw.Casualty.sample false false,100000)))
  | .sec17206 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17206 (⟨⟨2005,1,31⟩,true,true,true,true⟩))
  | .sec17207_14 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17207_14 ((TaxLaw.DamageLaw.currentClaim false 15,⟨2025,[1,2],[2,3]⟩)))
  | .sec17208_1 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17208_1 (TaxLaw.AnnualTaxLaw.energyLoan true))
  | .sec17209 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17209 (⟨⟨2029,1,1⟩,true,true,2400⟩))
  | .sec17215 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17215 (⟨2025,true,2025,2500,3000,1000⟩))
  | .sec17225 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17225 ((TaxLaw.AnnualTaxLaw.annualInsurance 2026,TaxLaw.AnnualTaxLaw.millionDebt,120000)))
  | .sec17260 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17260 ((⟨true,1200,240⟩,.oil,⟨2024,1,1⟩)))
  | .sec17270 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17270 ((true,true,⟨10000,true⟩)))
  | .sec17271 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17271 ((TaxLaw.AnnualTaxLaw.additionalFive,TaxLaw.AnnualTaxLaw.contractEnd)))
  | .sec17275 => interpretationOf library individualExpenseBasesCode stateExpensePlan
      .individualExpenseBases .individualExpenseBases individualExpenseBases_every_paragraph (.sec17275 ((500,0,300)))
  | .sec17276_21 => interpretationOf library incomeAcrossPeriodsCode allocateByPeriod
      .incomeAcrossPeriods .incomeAcrossPeriods incomeAcrossPeriods_every_paragraph (.sec17276_21 (TaxLaw.CarryLaw.nearOne 2009))
  | .sec17276_23 => interpretationOf library incomeAcrossPeriodsCode allocateByPeriod
      .incomeAcrossPeriods .incomeAcrossPeriods incomeAcrossPeriods_every_paragraph (.sec17276_23 (TaxLaw.CarryLaw.nearOne 2020))
  | .sec17276_24 => interpretationOf library incomeAcrossPeriodsCode allocateByPeriod
      .incomeAcrossPeriods .incomeAcrossPeriods incomeAcrossPeriods_every_paragraph (.sec17276_24 (budgetFreeze 20000))
  | .sec17280 => interpretationOf library incomeAcrossPeriodsCode allocateByPeriod
      .incomeAcrossPeriods .incomeAcrossPeriods incomeAcrossPeriods_every_paragraph (.sec17280 (exemptLoanSample))
  | .sec17301_3 => interpretationOf library incomeAcrossPeriodsCode allocateByPeriod
      .incomeAcrossPeriods .incomeAcrossPeriods incomeAcrossPeriods_every_paragraph (.sec17301_3 (TaxLaw.ExchangeGainLaw.moved))
  | .sec17302 => interpretationOf library incomeAcrossPeriodsCode allocateByPeriod
      .incomeAcrossPeriods .incomeAcrossPeriods incomeAcrossPeriods_every_paragraph (.sec17302 (.annual (TaxLaw.Sourced.sample true)))
  | .sec17307 => interpretationOf library incomeAcrossPeriodsCode allocateByPeriod
      .incomeAcrossPeriods .incomeAcrossPeriods incomeAcrossPeriods_every_paragraph (.sec17307 ((.retirement219,TaxLaw.ExchangeGainLaw.moved,TaxLaw.ExchangeGainLaw.moved)))
  | .sec17250 => interpretationOf library basisRecoveryYearsCode assetYearPlan
      .basisRecoveryYears .basisRecoveryYears basisRecoveryYears_every_paragraph (.sec17250 ((TaxLaw.ExpenseLaw.sub168 ["k"],TaxLaw.ExpenseLaw.vineyardIn 1997,TaxLaw.ExpenseLaw.plantIn true)))
  | .sec17250_5 => interpretationOf library basisRecoveryYearsCode assetYearPlan
      .basisRecoveryYears .basisRecoveryYears basisRecoveryYears_every_paragraph (.sec17250_5 (.participations))
  | .sec17255 => interpretationOf library basisRecoveryYearsCode assetYearPlan
      .basisRecoveryYears .basisRecoveryYears basisRecoveryYears_every_paragraph (.sec17255 (leaseBed179 72))
  | .secUS_169 => interpretationOf library basisRecoveryYearsCode assetYearPlan
      .basisRecoveryYears .basisRecoveryYears basisRecoveryYears_every_paragraph (.secUS_169 (airPlantMonth 2))
  | .secUS_179 => interpretationOf library basisRecoveryYearsCode assetYearPlan
      .basisRecoveryYears .basisRecoveryYears basisRecoveryYears_every_paragraph (.secUS_179 (leaseBed179 71))

def catalog : List Code := [
  .sec18031_5, .sec18036, .sec18039, .sec18042, .sec18171,
  .sec18171_5, .sec18178, .secUS_1031, .secUS_1032, .secUS_1035,
  .secUS_1036, .secUS_1037, .secUS_1052, .sec17054, .sec17054_1,
  .sec17054_5, .sec17054_7, .sec17055, .sec17061, .sec17072,
  .sec17073, .sec17073_5, .sec17077, .sec17052, .sec17052_1,
  .sec17052_2, .sec17039, .sec17039_2, .sec17052_10, .sec17052_11,
  .sec17053_5, .sec17131_1, .sec17131_2, .sec17155, .sec17147_7,
  .secUS_139F, .secUS_107, .secUS_122, .secUS_139B, .secUS_139C,
  .sec17156_2, .sec17156, .sec17131_4, .sec17131_7, .sec17131_12,
  .sec17131_15, .sec17131_21, .sec17131_22, .sec17132_3, .sec17132_4,
  .sec17132_5, .sec17132_8, .sec17132_9, .sec17132_10, .sec17132_11,
  .sec17138, .sec17141_5, .secUS_1341, .sec17049, .sec17052_6,
  .sec17052_25, .sec17082, .sec17085, .sec17085_7, .secUS_86,
  .sec17087, .sec17087_5, .sec17088, .sec17091, .secUS_123,
  .secUS_139, .secUS_139M, .sec17138_8, .sec17139_2, .sec17139_3,
  .sec17140_5, .sec17142_5, .secUS_112, .secUS_134, .sec17144,
  .sec17144_5, .sec17144_8, .sec17145, .sec17149, .sec17151,
  .secUS_127, .secUS_117, .secUS_84, .secUS_121, .sec17152,
  .sec17201_3, .sec17203, .sec17204, .sec17206, .sec17207_14,
  .sec17208_1, .sec17209, .sec17215, .sec17225, .sec17260,
  .sec17270, .sec17271, .sec17275, .sec17276_21, .sec17276_23,
  .sec17276_24, .sec17280, .sec17301_3, .sec17302, .sec17307,
  .sec17250, .sec17250_5, .sec17255, .secUS_169, .secUS_179]
end TaxLaw.IncomeDeductionsTransferEventsLaw
