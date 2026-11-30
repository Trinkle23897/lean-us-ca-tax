import TaxLaw.CorporateEarningsRpiiCoverageRules
namespace TaxLaw.CorporateEarningsRpiiCoverageLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def rpiiCoverageCode : InsuredPersonsAbroad → Code
  | .coverage953 .. => .coverage953

theorem rpiiCoverage_every_paragraph (x : InsuredPersonsAbroad) :
    coveredRows (rpiiCoveragePlan x) (rpiiCoverageCode x).words ∧
    consequence ⟨rpiiCoverageCode x,some true,.rpiiCoverage x⟩ = .effect (.rpiiCoverage (decidePlan (rpiiCoveragePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def baseCompaniesCode : ForeignTransactions → Code
  | .classification954 .. => .classification954

theorem baseCompanies_every_paragraph (x : ForeignTransactions) :
    coveredRows (baseCompaniesPlan x) (baseCompaniesCode x).words ∧
    consequence ⟨baseCompaniesCode x,some true,.baseCompanies x⟩ = .effect (.baseCompanies (decidePlan (baseCompaniesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foreignMoneyCode : InternationalAccountFacts → Code
  | .overseas982 .. => .overseas982
  | .currency985 .. => .currency985
  | .translated986 .. => .translated986
  | .remit987 .. => .remit987
  | .applicable989 .. => .applicable989

theorem foreignMoney_every_paragraph (x : InternationalAccountFacts) :
    coveredRows (foreignMoneyPlan x) (foreignMoneyCode x).words ∧
    consequence ⟨foreignMoneyCode x,some true,.foreignMoney x⟩ = .effect (.foreignMoney (decidePlan (foreignMoneyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def exportSaleMethodsCode : DomesticExportTests → Code
  | .domestic991 .. => .domestic991
  | .status992 .. => .status992
  | .deals993 .. => .deals993
  | .commission994 .. => .commission994

theorem exportSaleMethods_every_paragraph (x : DomesticExportTests) :
    coveredRows (exportSaleMethodsPlan x) (exportSaleMethodsCode x).words ∧
    consequence ⟨exportSaleMethodsCode x,some true,.exportSaleMethods x⟩ = .effect (.exportSaleMethods (decidePlan (exportSaleMethodsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def discDistributionsCode : StockOfExporter → Code
  | .owners995 .. => .owners995
  | .priority996 .. => .priority996
  | .basis997 .. => .basis997

theorem discDistributions_every_paragraph (x : StockOfExporter) :
    coveredRows (discDistributionsPlan x) (discDistributionsCode x).words ∧
    consequence ⟨discDistributionsCode x,some true,.discDistributions x⟩ = .effect (.discDistributions (decidePlan (discDistributionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def historicForeignTransitionCode : TransitionInquiry → Code
  | .deferred965 .. => .deferred965

theorem historicForeignTransition_every_paragraph (x : TransitionInquiry) :
    coveredRows (historicForeignTransitionPlan x) (historicForeignTransitionCode x).words ∧
    consequence ⟨historicForeignTransitionCode x,some true,.historicForeignTransition x⟩ = .effect (.historicForeignTransition (decidePlan (historicForeignTransitionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def carryLocalDisasterCode : CountyDamage → Code
  | .tax17207 .. => .tax17207
  | .tax24347z5 .. => .tax24347z5
  | .tax17207z2 .. => .tax17207z2
  | .tax24347z7 .. => .tax24347z7
  | .tax17207z3 .. => .tax17207z3
  | .tax24347z8 .. => .tax24347z8
  | .tax17207z6 .. => .tax17207z6
  | .tax24347z9 .. => .tax24347z9
  | .tax17207z7 .. => .tax17207z7
  | .tax24347z6 .. => .tax24347z6
  | .tax17207z8 .. => .tax17207z8
  | .tax24347z10 .. => .tax24347z10
  | .tax17207z11 .. => .tax17207z11
  | .tax24347z11 .. => .tax24347z11
  | .tax17207z12 .. => .tax17207z12
  | .tax24347z12 .. => .tax24347z12
  | .tax17207z13 .. => .tax17207z13
  | .tax24347z13 .. => .tax24347z13
  | .tax17207z4 .. => .tax17207z4
  | .tax24347z4 .. => .tax24347z4
  | .tax24347z14 .. => .tax24347z14

theorem carryLocalDisaster_every_paragraph (x : CountyDamage) :
    coveredRows (carryLocalDisasterPlan x) (carryLocalDisasterCode x).words ∧
    consequence ⟨carryLocalDisasterCode x,some true,.carryLocalDisaster x⟩ = .effect (.carryLocalDisaster (decidePlan (carryLocalDisasterPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def environmentalAwardsCode : VictimProtection → Code
  | .tax17138z5 .. => .tax17138z5
  | .tax17138z6 .. => .tax17138z6
  | .tax17138z7 .. => .tax17138z7
  | .tax24309z1 .. => .tax24309z1
  | .tax24309z2 .. => .tax24309z2
  | .tax24309z3 .. => .tax24309z3
  | .tax24309z6 .. => .tax24309z6
  | .tax24309z7 .. => .tax24309z7
  | .tax17138z4 .. => .tax17138z4
  | .tax24308z8 .. => .tax24308z8
  | .tax17157z5 .. => .tax17157z5
  | .tax24309z9 .. => .tax24309z9
  | .tax24308z10 .. => .tax24308z10

theorem environmentalAwards_every_paragraph (x : VictimProtection) :
    coveredRows (environmentalAwardsPlan x) (environmentalAwardsCode x).words ∧
    consequence ⟨environmentalAwardsCode x,some true,.environmentalAwards x⟩ = .effect (.environmentalAwards (decidePlan (environmentalAwardsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateGrantSchedulesCode : GrantsAndUtilityBills → Code
  | .tax17158z2 .. => .tax17158z2
  | .tax24308z2 .. => .tax24308z2
  | .tax17158z3 .. => .tax17158z3
  | .tax24308z3 .. => .tax24308z3
  | .tax17131z8 .. => .tax17131z8
  | .tax24308z6 .. => .tax24308z6
  | .tax17131z16 .. => .tax17131z16
  | .tax24308z4 .. => .tax24308z4
  | .tax17131z17 .. => .tax17131z17
  | .tax24308z5y2022320 .. => .tax24308z5y2022320
  | .tax17131z20 .. => .tax17131z20
  | .tax17138z2 .. => .tax17138z2
  | .tax24308z9 .. => .tax24308z9
  | .tax17158z1 .. => .tax17158z1
  | .tax24311 .. => .tax24311
  | .tax17158 .. => .tax17158
  | .tax24312 .. => .tax24312
  | .tax24310z5 .. => .tax24310z5
  | .tax17138z1 .. => .tax17138z1
  | .tax24308z1 .. => .tax24308z1
  | .tax17138z3 .. => .tax17138z3
  | .tax24308z7 .. => .tax24308z7
  | .tax17135z5 .. => .tax17135z5
  | .tax24308z5y1994223 .. => .tax24308z5y1994223
  | .tax17136 .. => .tax17136
  | .tax24308 .. => .tax24308
  | .tax24326 .. => .tax24326
  | .tax17133z5 .. => .tax17133z5
  | .tax24314 .. => .tax24314
  | .tax24310 .. => .tax24310

theorem stateGrantSchedules_every_paragraph (x : GrantsAndUtilityBills) :
    coveredRows (stateGrantSchedulesPlan x) (stateGrantSchedulesCode x).words ∧
    consequence ⟨stateGrantSchedulesCode x,some true,.stateGrantSchedules x⟩ = .effect (.stateGrantSchedules (decidePlan (stateGrantSchedulesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def enterpriseGrossSourcesCode : CaliforniaCompanyInclusions → Code
  | .tax24251 .. => .tax24251
  | .tax24271 .. => .tax24271
  | .tax24272z5 .. => .tax24272z5
  | .tax17088z3 .. => .tax17088z3
  | .tax24273 .. => .tax24273
  | .tax24273z5 .. => .tax24273z5
  | .tax17086 .. => .tax17086
  | .tax24305 .. => .tax24305
  | .tax24307 .. => .tax24307
  | .tax24309z5 .. => .tax24309z5
  | .tax24320 .. => .tax24320
  | .tax24321 .. => .tax24321
  | .tax24324 .. => .tax24324

theorem enterpriseGrossSources_every_paragraph (x : CaliforniaCompanyInclusions) :
    coveredRows (enterpriseGrossSourcesPlan x) (enterpriseGrossSourcesCode x).words ∧
    consequence ⟨enterpriseGrossSourcesCode x,some true,.enterpriseGrossSources x⟩ = .effect (.enterpriseGrossSources (decidePlan (enterpriseGrossSourcesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def schoolPlanStatesCode : EducationPlanStatus → Code
  | .tax17140 .. => .tax17140
  | .tax24306 .. => .tax24306
  | .tax17140z3 .. => .tax17140z3
  | .tax23711 .. => .tax23711
  | .tax17140z4 .. => .tax17140z4
  | .tax23711z4 .. => .tax23711z4

theorem schoolPlanStates_every_paragraph (x : EducationPlanStatus) :
    coveredRows (schoolPlanStatesPlan x) (schoolPlanStatesCode x).words ∧
    consequence ⟨schoolPlanStatesCode x,some true,.schoolPlanStates x⟩ = .effect (.schoolPlanStates (decidePlan (schoolPlanStatesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def businessCreditTurnsCode : CapOrElection → Code
  | .tax23036 .. => .tax23036
  | .tax23036z2 .. => .tax23036z2
  | .tax17039z3 .. => .tax17039z3
  | .tax23036z3 .. => .tax23036z3
  | .tax17039z4 .. => .tax17039z4
  | .tax23036z4 .. => .tax23036z4
  | .tax17039z5 .. => .tax17039z5
  | .tax23036z5 .. => .tax23036z5
  | .tax17039z6 .. => .tax17039z6
  | .tax23036z6 .. => .tax23036z6

theorem businessCreditTurns_every_paragraph (x : CapOrElection) :
    coveredRows (businessCreditTurnsPlan x) (businessCreditTurnsCode x).words ∧
    consequence ⟨businessCreditTurnsCode x,some true,.businessCreditTurns x⟩ = .effect (.businessCreditTurns (decidePlan (businessCreditTurnsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .coverage953 => interpretationOf library rpiiCoverageCode rpiiCoveragePlan
      .rpiiCoverage .rpiiCoverage rpiiCoverage_every_paragraph (.coverage953 (insuranceShareExample .unused))
  | .classification954 => interpretationOf library baseCompaniesCode baseCompaniesPlan
      .baseCompanies .baseCompanies baseCompanies_every_paragraph (.classification954 (outsideBusiness 31))
  | .overseas982 => interpretationOf library foreignMoneyCode foreignMoneyPlan
      .foreignMoney .foreignMoney foreignMoney_every_paragraph (.overseas982 (springProduction 10))
  | .currency985 => interpretationOf library foreignMoneyCode foreignMoneyPlan
      .foreignMoney .foreignMoney foreignMoney_every_paragraph (.currency985 euroBooks)
  | .translated986 => interpretationOf library foreignMoneyCode foreignMoneyPlan
      .foreignMoney .foreignMoney foreignMoney_every_paragraph (.translated986 (foreignTaxExchange true))
  | .remit987 => interpretationOf library foreignMoneyCode foreignMoneyPlan
      .foreignMoney .foreignMoney foreignMoney_every_paragraph (.remit987 [cashBranchYear false])
  | .applicable989 => interpretationOf library foreignMoneyCode foreignMoneyPlan
      .foreignMoney .foreignMoney foreignMoney_every_paragraph (.applicable989 (foreignProfitSample .investment956))
  | .domestic991 => interpretationOf library exportSaleMethodsCode exportSaleMethodsPlan
      .exportSaleMethods .exportSaleMethods exportSaleMethods_every_paragraph (.domestic991 (salesCommissionCompany 260000))
  | .status992 => interpretationOf library exportSaleMethodsCode exportSaleMethodsPlan
      .exportSaleMethods .exportSaleMethods exportSaleMethods_every_paragraph (.status992 (paidToQualify 15))
  | .deals993 => interpretationOf library exportSaleMethodsCode exportSaleMethodsPlan
      .exportSaleMethods .exportSaleMethods exportSaleMethods_every_paragraph (.deals993 (commissionAssets 259999))
  | .commission994 => interpretationOf library exportSaleMethodsCode exportSaleMethodsPlan
      .exportSaleMethods .exportSaleMethods exportSaleMethods_every_paragraph (.commission994 (commissioningSale true))
  | .owners995 => interpretationOf library discDistributionsCode discDistributionsPlan
      .discDistributions .discDistributions discDistributions_every_paragraph (.owners995 corporateExportStock)
  | .priority996 => interpretationOf library discDistributionsCode discDistributionsPlan
      .discDistributions .discDistributions discDistributions_every_paragraph (.priority996 corporateExportStock)
  | .basis997 => interpretationOf library discDistributionsCode discDistributionsPlan
      .discDistributions .discDistributions discDistributions_every_paragraph (.basis997 equipmentFromDISC)
  | .deferred965 => interpretationOf library historicForeignTransitionCode historicForeignTransitionPlan
      .historicForeignTransition .historicForeignTransition historicForeignTransition_every_paragraph (.deferred965 transitionWithStateFiling)
  | .tax17207 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax17207 (disasterReturn 43 false false))
  | .tax24347z5 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z5 (disasterReturn 43 true false))
  | .tax17207z2 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax17207z2 (disasterReturn 44 false false))
  | .tax24347z7 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z7 (disasterReturn 44 true false))
  | .tax17207z3 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax17207z3 (disasterReturn 45 false false))
  | .tax24347z8 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z8 (disasterReturn 45 true false))
  | .tax17207z6 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax17207z6 (disasterReturn 49 false false))
  | .tax24347z9 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z9 (disasterReturn 49 true false))
  | .tax17207z7 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax17207z7 (disasterReturn 50 false false))
  | .tax24347z6 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z6 (disasterReturn 50 true false))
  | .tax17207z8 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax17207z8 (disasterReturn 51 false false))
  | .tax24347z10 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z10 (disasterReturn 51 true false))
  | .tax17207z11 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax17207z11 (disasterReturn 52 false false))
  | .tax24347z11 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z11 (disasterReturn 52 true false))
  | .tax17207z12 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax17207z12 (disasterReturn 53 false false))
  | .tax24347z12 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z12 (disasterReturn 53 true false))
  | .tax17207z13 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax17207z13 (disasterReturn 54 false false))
  | .tax24347z13 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z13 (disasterReturn 54 true false))
  | .tax17207z4 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax17207z4 ⟨⟨2025,4,1⟩,true,true,true,88000⟩)
  | .tax24347z4 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z4 ⟨⟨2025,4,1⟩,true,true,true,88000⟩)
  | .tax24347z14 => interpretationOf library carryLocalDisasterCode carryLocalDisasterPlan
      .carryLocalDisaster .carryLocalDisaster carryLocalDisaster_every_paragraph (.tax24347z14 (TaxLaw.DamageLaw.currentClaim true 15))
  | .tax17138z5 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax17138z5 (stateFireFile .trust))
  | .tax17138z6 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax17138z6 (stateFireFile .edison))
  | .tax17138z7 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax17138z7 (stateFireFile .general))
  | .tax24309z1 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax24309z1 (stateFireFile .edison))
  | .tax24309z2 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax24309z2 (stateFireFile .general))
  | .tax24309z3 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax24309z3 (stateFireFile .trust))
  | .tax24309z6 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax24309z6 (stateFireFile .kincade))
  | .tax24309z7 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax24309z7 (stateFireFile .zogg))
  | .tax17138z4 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax17138z4 (remediationExample false))
  | .tax24308z8 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax24308z8 (remediationExample true))
  | .tax17157z5 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax17157z5 (TaxLaw.ProtectedLaw.eventFromInsurer ⟨2024,3,1⟩))
  | .tax24309z9 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax24309z9 (TaxLaw.ProtectedLaw.eventFromInsurer ⟨2024,3,1⟩))
  | .tax24308z10 => interpretationOf library environmentalAwardsCode environmentalAwardsPlan
      .environmentalAwards .environmentalAwards environmentalAwards_every_paragraph (.tax24308z10 ⟨2025,.financialAssistance8654,true,true,6000⟩)
  | .tax17158z2 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17158z2 (rolloverGrant .restaurant9009c 7501))
  | .tax24308z2 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24308z2 (rolloverGrant .restaurant9009c 7501))
  | .tax17158z3 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17158z3 (rolloverGrant .venue9009a 7501))
  | .tax24308z3 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24308z3 (rolloverGrant .venue9009a 7501))
  | .tax17131z8 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17131z8 (rolloverGrant .pppSecondDraw 7500))
  | .tax24308z6 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24308z6 (rolloverGrant .pppSecondDraw 7500))
  | .tax17131z16 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17131z16 (grantInYear .waterArpa 2025))
  | .tax24308z4 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24308z4 (grantInYear .waterArpa 2025))
  | .tax17131z17 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17131z17 (grantInYear .arrearageArpa 2025))
  | .tax24308z5y2022320 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24308z5y2022320 (grantInYear .arrearageArpa 2025))
  | .tax17131z20 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17131z20 (grantInYear .arrearage2022 2025))
  | .tax17138z2 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17138z2 (grantInYear .publicWaterOrGovernmentTurf 2025))
  | .tax24308z9 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24308z9 (grantInYear .publicWaterOrGovernmentTurf 2025))
  | .tax17158z1 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17158z1 (grantInYear .osbaMicro 2024))
  | .tax24311 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24311 (grantInYear .osbaMicro 2024))
  | .tax17158 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17158 (grantInYear .osbaSickLeave 2025))
  | .tax24312 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24312 (grantInYear .osbaSickLeave 2025))
  | .tax24310z5 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24310z5 (grantInYear .transfer6418 2025))
  | .tax17138z1 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17138z1 TaxLaw.ExclusionLaw.roof)
  | .tax24308z1 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24308z1 TaxLaw.ExclusionLaw.roof)
  | .tax17138z3 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17138z3 (TaxLaw.ExclusionLaw.seismic 11))
  | .tax24308z7 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24308z7 (TaxLaw.ExclusionLaw.seismic 11))
  | .tax17135z5 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17135z5 ⟨true,.usStewardship,800⟩)
  | .tax24308z5y1994223 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24308z5y1994223 ⟨true,.usStewardship,800⟩)
  | .tax17136 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17136 ⟨1985,true,false,900⟩)
  | .tax24308 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24308 ⟨1985,true,false,900⟩)
  | .tax24326 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24326 ⟨⟨2025,2,1⟩,⟨true,true,false,800⟩⟩)
  | .tax17133z5 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax17133z5 ⟨true,-4000⟩)
  | .tax24314 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24314 ⟨true,-4000⟩)
  | .tax24310 => interpretationOf library stateGrantSchedulesCode stateGrantSchedulesPlan
      .stateGrantSchedules .stateGrantSchedules stateGrantSchedules_every_paragraph (.tax24310 (.adjustment (.other true ⟨8000,1000,2500⟩)))
  | .tax24251 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24251 assessedAcrossYears)
  | .tax24271 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24271 ⟨76000,[12000],[3600],true⟩)
  | .tax24272z5 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24272z5 (vesselExample true))
  | .tax17088z3 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax17088z3 (vesselExample false))
  | .tax24273 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24273 (TaxLaw.ReceiptsLaw.repayCCC true))
  | .tax24273z5 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24273z5 (TaxLaw.ReceiptsLaw.farmReturn false))
  | .tax17086 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax17086 (TaxLaw.ReceiptsLaw.farmReturn false))
  | .tax24305 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24305 (TaxLaw.Proceeds.employer 2))
  | .tax24307 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24307 companyInsolvent)
  | .tax24309z5 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24309z5 (TaxLaw.ProtectedLaw.improving 1))
  | .tax24320 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24320 (TaxLaw.CompanyGroupLaw.portCarrier false))
  | .tax24321 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24321 (TaxLaw.CompanyGroupLaw.portCarrier false))
  | .tax24324 => interpretationOf library enterpriseGrossSourcesCode enterpriseGrossSourcesPlan
      .enterpriseGrossSources .enterpriseGrossSources enterpriseGrossSources_every_paragraph (.tax24324 (TaxLaw.CompanyGroupLaw.historicRecovery 8000))
  | .tax17140 => interpretationOf library schoolPlanStatesCode schoolPlanStatesPlan
      .schoolPlanStates .schoolPlanStates schoolPlanStates_every_paragraph (.tax17140 (goldenPlan 2001))
  | .tax24306 => interpretationOf library schoolPlanStatesCode schoolPlanStatesPlan
      .schoolPlanStates .schoolPlanStates schoolPlanStates_every_paragraph (.tax24306 (goldenPlan 2001))
  | .tax17140z3 => interpretationOf library schoolPlanStatesCode schoolPlanStatesPlan
      .schoolPlanStates .schoolPlanStates schoolPlanStates_every_paragraph (.tax17140z3 rolledIntoIRA)
  | .tax23711 => interpretationOf library schoolPlanStatesCode schoolPlanStatesPlan
      .schoolPlanStates .schoolPlanStates schoolPlanStates_every_paragraph (.tax23711 rolledIntoIRA)
  | .tax17140z4 => interpretationOf library schoolPlanStatesCode schoolPlanStatesPlan
      .schoolPlanStates .schoolPlanStates schoolPlanStates_every_paragraph (.tax17140z4 disabilityFigures)
  | .tax23711z4 => interpretationOf library schoolPlanStatesCode schoolPlanStatesPlan
      .schoolPlanStates .schoolPlanStates schoolPlanStates_every_paragraph (.tax23711z4 disabilityFigures)
  | .tax23036 => interpretationOf library businessCreditTurnsCode businessCreditTurnsPlan
      .businessCreditTurns .businessCreditTurns businessCreditTurns_every_paragraph (.tax23036 (creditOrderTrial true))
  | .tax23036z2 => interpretationOf library businessCreditTurnsCode businessCreditTurnsPlan
      .businessCreditTurns .businessCreditTurns businessCreditTurns_every_paragraph (.tax23036z2 (ceilingAt .half true))
  | .tax17039z3 => interpretationOf library businessCreditTurnsCode businessCreditTurnsPlan
      .businessCreditTurns .businessCreditTurns businessCreditTurns_every_paragraph (.tax17039z3 (ceilingAt .recovery false))
  | .tax23036z3 => interpretationOf library businessCreditTurnsCode businessCreditTurnsPlan
      .businessCreditTurns .businessCreditTurns businessCreditTurns_every_paragraph (.tax23036z3 (ceilingAt .recovery true))
  | .tax17039z4 => interpretationOf library businessCreditTurnsCode businessCreditTurnsPlan
      .businessCreditTurns .businessCreditTurns businessCreditTurns_every_paragraph (.tax17039z4 (jointCeilingExample false))
  | .tax23036z4 => interpretationOf library businessCreditTurnsCode businessCreditTurnsPlan
      .businessCreditTurns .businessCreditTurns businessCreditTurns_every_paragraph (.tax23036z4 (jointCeilingExample true))
  | .tax17039z5 => interpretationOf library businessCreditTurnsCode businessCreditTurnsPlan
      .businessCreditTurns .businessCreditTurns businessCreditTurns_every_paragraph (.tax17039z5 (deferredCapExample false))
  | .tax23036z5 => interpretationOf library businessCreditTurnsCode businessCreditTurnsPlan
      .businessCreditTurns .businessCreditTurns businessCreditTurns_every_paragraph (.tax23036z5 (deferredCapExample true))
  | .tax17039z6 => interpretationOf library businessCreditTurnsCode businessCreditTurnsPlan
      .businessCreditTurns .businessCreditTurns businessCreditTurns_every_paragraph (.tax17039z6 (ceilingAt .after2029 false))
  | .tax23036z6 => interpretationOf library businessCreditTurnsCode businessCreditTurnsPlan
      .businessCreditTurns .businessCreditTurns businessCreditTurns_every_paragraph (.tax23036z6 (ceilingAt .after2029 true))

def catalog : List Code := [
  .coverage953, .classification954, .overseas982, .currency985, .translated986,
  .remit987, .applicable989, .domestic991, .status992, .deals993,
  .commission994, .owners995, .priority996, .basis997, .deferred965,
  .tax17207, .tax24347z5, .tax17207z2, .tax24347z7, .tax17207z3,
  .tax24347z8, .tax17207z6, .tax24347z9, .tax17207z7, .tax24347z6,
  .tax17207z8, .tax24347z10, .tax17207z11, .tax24347z11, .tax17207z12,
  .tax24347z12, .tax17207z13, .tax24347z13, .tax17207z4, .tax24347z4,
  .tax24347z14, .tax17138z5, .tax17138z6, .tax17138z7, .tax24309z1,
  .tax24309z2, .tax24309z3, .tax24309z6, .tax24309z7, .tax17138z4,
  .tax24308z8, .tax17157z5, .tax24309z9, .tax24308z10, .tax17158z2,
  .tax24308z2, .tax17158z3, .tax24308z3, .tax17131z8, .tax24308z6,
  .tax17131z16, .tax24308z4, .tax17131z17, .tax24308z5y2022320, .tax17131z20,
  .tax17138z2, .tax24308z9, .tax17158z1, .tax24311, .tax17158,
  .tax24312, .tax24310z5, .tax17138z1, .tax24308z1, .tax17138z3,
  .tax24308z7, .tax17135z5, .tax24308z5y1994223, .tax17136, .tax24308,
  .tax24326, .tax17133z5, .tax24314, .tax24310, .tax24251,
  .tax24271, .tax24272z5, .tax17088z3, .tax24273, .tax24273z5,
  .tax17086, .tax24305, .tax24307, .tax24309z5, .tax24320,
  .tax24321, .tax24324, .tax17140, .tax24306, .tax17140z3,
  .tax23711, .tax17140z4, .tax23711z4, .tax23036, .tax23036z2,
  .tax17039z3, .tax23036z3, .tax17039z4, .tax23036z4, .tax17039z5,
  .tax23036z5, .tax17039z6, .tax23036z6]
end TaxLaw.CorporateEarningsRpiiCoverageLaw
