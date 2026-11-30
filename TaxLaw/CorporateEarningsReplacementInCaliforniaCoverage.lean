import TaxLaw.CorporateEarningsReplacementInCaliforniaRules
namespace TaxLaw.CorporateEarningsReplacementInCaliforniaLaw
open Lean
open TaxLaw.CorporateEarningsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def replacementInCaliforniaCode : WhichLocalTransfer → Code
  | .tax18415 .. => .tax18415
  | .tax18417 .. => .tax18417
  | .tax24941z5 .. => .tax24941z5
  | .tax24942 .. => .tax24942
  | .tax24943 .. => .tax24943
  | .tax24944 .. => .tax24944
  | .tax24945 .. => .tax24945
  | .tax24947 .. => .tax24947
  | .tax24949z1 .. => .tax24949z1
  | .tax24949z2 .. => .tax24949z2
  | .tax24949z5 .. => .tax24949z5
  | .tax24952 .. => .tax24952
  | .tax18032 .. => .tax18032
  | .tax24953 .. => .tax24953
  | .tax18041z5 .. => .tax18041z5
  | .tax24955 .. => .tax24955

theorem replacementInCalifornia_every_paragraph (x : WhichLocalTransfer) :
    coveredRows (replacementInCaliforniaPlan x) (replacementInCaliforniaCode x).words ∧
    consequence ⟨replacementInCaliforniaCode x,some true,.replacementInCalifornia x⟩ = .effect (.replacementInCalifornia (decidePlan (replacementInCaliforniaPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateExpenseClaimsCode : EmployerChargeQuestion → Code
  | .tax24343 .. => .tax24343
  | .tax24343z1 .. => .tax24343z1
  | .tax17201z2 .. => .tax17201z2
  | .tax24343z2 .. => .tax24343z2
  | .tax17269 .. => .tax17269
  | .tax24343z5 .. => .tax24343z5
  | .tax24344z5 .. => .tax24344z5
  | .tax17224 .. => .tax17224
  | .tax24345 .. => .tax24345
  | .tax24346 .. => .tax24346
  | .tax24347 .. => .tax24347
  | .tax24348 .. => .tax24348

theorem stateExpenseClaims_every_paragraph (x : EmployerChargeQuestion) :
    coveredRows (stateExpenseClaimsPlan x) (stateExpenseClaimsCode x).words ∧
    consequence ⟨stateExpenseClaimsCode x,some true,.stateExpenseClaims x⟩ = .effect (.stateExpenseClaims (decidePlan (stateExpenseClaimsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateDepreciationCode : StateExpenseAsset → Code
  | .tax24349 .. => .tax24349
  | .tax24349z1 .. => .tax24349z1
  | .tax24350 .. => .tax24350
  | .tax24352z5 .. => .tax24352z5
  | .tax24353 .. => .tax24353
  | .tax24354z1 .. => .tax24354z1
  | .tax24356 .. => .tax24356
  | .tax24356z1 .. => .tax24356z1

theorem stateDepreciation_every_paragraph (x : StateExpenseAsset) :
    coveredRows (stateDepreciationPlan x) (stateDepreciationCode x).words ∧
    consequence ⟨stateDepreciationCode x,some true,.stateDepreciation x⟩ = .effect (.stateDepreciation (decidePlan (stateDepreciationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def corporateGivingEventsCode : CorporateGivingEvent → Code
  | .tax24357 .. => .tax24357
  | .tax24357z1 .. => .tax24357z1
  | .tax24357z2 .. => .tax24357z2
  | .tax24357z4 .. => .tax24357z4
  | .tax24357z7 .. => .tax24357z7
  | .tax24357z8 .. => .tax24357z8
  | .tax24357z9 .. => .tax24357z9
  | .tax24357z10 .. => .tax24357z10
  | .tax24358 .. => .tax24358
  | .tax24359 .. => .tax24359
  | .tax24359z1 .. => .tax24359z1

theorem corporateGivingEvents_every_paragraph (x : CorporateGivingEvent) :
    coveredRows (corporateGivingEventsPlan x) (corporateGivingEventsCode x).words ∧
    consequence ⟨corporateGivingEventsCode x,some true,.corporateGivingEvents x⟩ = .effect (.corporateGivingEvents (decidePlan (corporateGivingEventsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def corporateOutlayChoicesCode : LocalOutlayChoice → Code
  | .tax24360 .. => .tax24360
  | .tax24361 .. => .tax24361
  | .tax24362 .. => .tax24362
  | .tax24363z5 .. => .tax24363z5
  | .tax24365 .. => .tax24365
  | .tax24368z1 .. => .tax24368z1
  | .tax17279z4 .. => .tax17279z4
  | .tax24369z4 .. => .tax24369z4
  | .tax24372z3 .. => .tax24372z3
  | .tax24372z5 .. => .tax24372z5
  | .tax24377 .. => .tax24377
  | .tax24382 .. => .tax24382
  | .tax24383 .. => .tax24383
  | .tax24404 .. => .tax24404
  | .tax24405 .. => .tax24405
  | .tax24406 .. => .tax24406
  | .tax24406z5 .. => .tax24406z5
  | .tax24414 .. => .tax24414
  | .tax17278 .. => .tax17278
  | .tax24415 .. => .tax24415

theorem corporateOutlayChoices_every_paragraph (x : LocalOutlayChoice) :
    coveredRows (corporateOutlayChoicesPlan x) (corporateOutlayChoicesCode x).words ∧
    consequence ⟨corporateOutlayChoicesCode x,some true,.corporateOutlayChoices x⟩ = .effect (.corporateOutlayChoices (decidePlan (corporateOutlayChoicesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def companyDisallowanceCode : CompanyDisallowance → Code
  | .us269 .. => .us269
  | .tax24431 .. => .tax24431
  | .us271 .. => .us271
  | .tax24434 .. => .tax24434
  | .us279 .. => .us279
  | .tax24438 .. => .tax24438
  | .us291 .. => .us291
  | .tax24449 .. => .tax24449

theorem companyDisallowance_every_paragraph (x : CompanyDisallowance) :
    coveredRows (companyDisallowancePlan x) (companyDisallowanceCode x).words ∧
    consequence ⟨companyDisallowanceCode x,some true,.companyDisallowance x⟩ = .effect (.companyDisallowance (decidePlan (companyDisallowancePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stateDisallowedItemsCode : CostsUnderStateRestrictions → Code
  | .tax24422 .. => .tax24422
  | .tax24422z3 .. => .tax24422z3
  | .tax17563z51 .. => .tax17563z51
  | .tax17282 .. => .tax17282
  | .tax24436z1 .. => .tax24436z1
  | .tax17274 .. => .tax17274
  | .tax24436z5 .. => .tax24436z5
  | .tax24440 .. => .tax24440
  | .tax24442 .. => .tax24442
  | .tax17299z9 .. => .tax17299z9
  | .tax24448 .. => .tax24448

theorem stateDisallowedItems_every_paragraph (x : CostsUnderStateRestrictions) :
    coveredRows (stateDisallowedItemsPlan x) (stateDisallowedItemsCode x).words ∧
    consequence ⟨stateDisallowedItemsCode x,some true,.stateDisallowedItems x⟩ = .effect (.stateDisallowedItems (decidePlan (stateDisallowedItemsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def whereGroupIncomeGoesCode : CaliforniaPartition → Code
  | .tax25101 .. => .tax25101
  | .tax25101z3 .. => .tax25101z3
  | .tax25106z5 .. => .tax25106z5
  | .tax25107 .. => .tax25107
  | .tax25120 .. => .tax25120
  | .tax25124 .. => .tax25124
  | .tax25125 .. => .tax25125
  | .tax25127 .. => .tax25127
  | .tax25128 .. => .tax25128
  | .tax25128z9 .. => .tax25128z9
  | .tax25133 .. => .tax25133
  | .tax25135 .. => .tax25135
  | .tax25136 .. => .tax25136
  | .tax25136z1 .. => .tax25136z1
  | .tax25137 .. => .tax25137
  | .tax25140 .. => .tax25140
  | .tax25141 .. => .tax25141

theorem whereGroupIncomeGoes_every_paragraph (x : CaliforniaPartition) :
    coveredRows (whereGroupIncomeGoesPlan x) (whereGroupIncomeGoesCode x).words ∧
    consequence ⟨whereGroupIncomeGoesCode x,some true,.whereGroupIncomeGoes x⟩ = .effect (.whereGroupIncomeGoes (decidePlan (whereGroupIncomeGoesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def foreignCombinedReportCode : WaterBoundary → Code
  | .tax25110 .. => .tax25110
  | .tax25111 .. => .tax25111
  | .tax25111z1 .. => .tax25111z1
  | .tax25112 .. => .tax25112
  | .tax25113 .. => .tax25113
  | .tax25114 .. => .tax25114

theorem foreignCombinedReport_every_paragraph (x : WaterBoundary) :
    coveredRows (foreignCombinedReportPlan x) (foreignCombinedReportCode x).words ∧
    consequence ⟨foreignCombinedReportCode x,some true,.foreignCombinedReport x⟩ = .effect (.foreignCombinedReport (decidePlan (foreignCombinedReportPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .tax18415 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax18415 (estimateEnactment 19142))
  | .tax18417 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax18417 ("Corp. 2104, 191(d)",true))
  | .tax24941z5 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24941z5 (TaxLaw.ExchangeGainLaw.below 2025))
  | .tax24942 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24942 (.moneyOrProperty,true))
  | .tax24943 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24943 (TaxLaw.ReplacementLaw.waterCompany,none))
  | .tax24944 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24944 (TaxLaw.ReplacementLaw.landCompensation false))
  | .tax24945 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24945 (true,some ⟨2026,11,1⟩))
  | .tax24947 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24947 ⟨false,155000,2000,2000,true,[200000,100000],0,145000,none⟩)
  | .tax24949z1 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24949z1 TaxLaw.ReplacementLaw.dryWeather)
  | .tax24949z2 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24949z2 (TaxLaw.ReplacementLaw.waterCompany,TaxLaw.ReplacementLaw.poster))
  | .tax24949z5 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24949z5 ⟨false,false,true,true,⟨true,0,240000,false,false⟩,.hazard .state true,false⟩)
  | .tax24952 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24952 TaxLaw.ExchangeGainLaw.debtRecovery)
  | .tax18032 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax18032 (missingStateStatement true))
  | .tax24953 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24953 (missingStateStatement true))
  | .tax18041z5 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax18041z5 (housingRedeployment true))
  | .tax24955 => interpretationOf library replacementInCaliforniaCode replacementInCaliforniaPlan
      .replacementInCalifornia .replacementInCalifornia replacementInCalifornia_every_paragraph (.tax24955 (housingRedeployment true))
  | .tax24343 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax24343 TaxLaw.AnnualTaxLaw.contractEnd)
  | .tax24343z1 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax24343z1 (TaxLaw.AnnualTaxLaw.bankPayment 30000000000))
  | .tax17201z2 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax17201z2 (TaxLaw.AnnualTaxLaw.bankPayment 30000000000))
  | .tax24343z2 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax24343z2 restrictedClubBill)
  | .tax17269 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax17269 restrictedClubBill)
  | .tax24343z5 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax24343z5 shareBusSeat)
  | .tax24344z5 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax24344z5 retiringBondCA)
  | .tax17224 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax17224 retiringBondCA)
  | .tax24345 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax24345 machineLevy)
  | .tax24346 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax24346 transferOnJulyFirst)
  | .tax24347 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax24347 bankDebtCA)
  | .tax24348 => interpretationOf library stateExpenseClaimsCode stateExpenseClaimsPlan
      .stateExpenseClaims .stateExpenseClaims stateExpenseClaims_every_paragraph (.tax24348 largeBankConversionCA)
  | .tax24349 => interpretationOf library stateDepreciationCode stateDepreciationPlan
      .stateDepreciation .stateDepreciation stateDepreciation_every_paragraph (.tax24349 decliningMachineCA)
  | .tax24349z1 => interpretationOf library stateDepreciationCode stateDepreciationPlan
      .stateDepreciation .stateDepreciation stateDepreciation_every_paragraph (.tax24349z1 passengerCA)
  | .tax24350 => interpretationOf library stateDepreciationCode stateDepreciationPlan
      .stateDepreciation .stateDepreciation stateDepreciation_every_paragraph (.tax24350 decliningMachineCA.work)
  | .tax24352z5 => interpretationOf library stateDepreciationCode stateDepreciationPlan
      .stateDepreciation .stateDepreciation stateDepreciation_every_paragraph (.tax24352z5 (TaxLaw.ExpenseLaw.writeDown 1000))
  | .tax24353 => interpretationOf library stateDepreciationCode stateDepreciationPlan
      .stateDepreciation .stateDepreciation stateDepreciation_every_paragraph (.tax24353 (500000,true))
  | .tax24354z1 => interpretationOf library stateDepreciationCode stateDepreciationPlan
      .stateDepreciation .stateDepreciation stateDepreciation_every_paragraph (.tax24354z1 (usedRentalCA 80000))
  | .tax24356 => interpretationOf library stateDepreciationCode stateDepreciationPlan
      .stateDepreciation .stateDepreciation stateDepreciation_every_paragraph (.tax24356 single179CA)
  | .tax24356z1 => interpretationOf library stateDepreciationCode stateDepreciationPlan
      .stateDepreciation .stateDepreciation stateDepreciation_every_paragraph (.tax24356z1 (.offShelfSoftware,2900))
  | .tax24357 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24357 (boardGivesCA 15))
  | .tax24357z1 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24357z1 (museumEventCA ⟨2025,1,1⟩))
  | .tax24357z2 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24357z2 ⟨false,false,false,false,2000,6000⟩)
  | .tax24357z4 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24357z4 ⟨true,12000,800,1100,400⟩)
  | .tax24357z7 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24357z7 (easementPhotos true))
  | .tax24357z8 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24357z8 (scienceMachine 2025))
  | .tax24357z9 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24357z9 (schoolMachine 2025))
  | .tax24357z10 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24357z10 athleticsCA)
  | .tax24358 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24358 savedFarmLimit)
  | .tax24359 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24359 (.charity true true true true true true true))
  | .tax24359z1 => interpretationOf library corporateGivingEventsCode corporateGivingEventsPlan
      .corporateGivingEvents .corporateGivingEvents corporateGivingEvents_every_paragraph (.tax24359z1 (3000,true,false,false))
  | .tax24360 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24360 electedCoupon)
  | .tax24361 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24361 (calledCoupon 4))
  | .tax24362 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24362 electedCoupon)
  | .tax24363z5 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24363z5 electedCoupon)
  | .tax24365 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24365 (TaxLaw.ExpenseLaw.projectYear 2025 true))
  | .tax24368z1 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24368z1 (TaxLaw.CompanyGroupLaw.leasedToAffiliate true, false))
  | .tax17279z4 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax17279z4 (TaxLaw.ExpenseLaw.cleanupIn 2025))
  | .tax24369z4 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24369z4 (TaxLaw.ExpenseLaw.cleanupIn 2025))
  | .tax24372z3 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24372z3 (TaxLaw.ExpenseLaw.filedIn 9))
  | .tax24372z5 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24372z5 (TaxLaw.ExpenseLaw.woodlot true))
  | .tax24377 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24377 (TaxLaw.ExpenseLaw.liming true))
  | .tax24382 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24382 (TaxLaw.CompanyGroupLaw.dwellingShares 8000))
  | .tax24383 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24383 accessibleRoomCA)
  | .tax24404 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24404 (TaxLaw.CompanyGroupLaw.farmAllocation 15))
  | .tax24405 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24405 TaxLaw.CompanyGroupLaw.unionExample)
  | .tax24406 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24406 (TaxLaw.CompanyGroupLaw.paidOnTime false false))
  | .tax24406z5 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24406z5 (TaxLaw.CompanyGroupLaw.paidOnTime true true))
  | .tax24414 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24414 (TaxLaw.CompanyGroupLaw.boughtInJuly none))
  | .tax17278 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax17278 (physicianPoolYear false))
  | .tax24415 => interpretationOf library corporateOutlayChoicesCode corporateOutlayChoicesPlan
      .corporateOutlayChoices .corporateOutlayChoices corporateOutlayChoices_every_paragraph (.tax24415 (physicianPoolYear true))
  | .us269 => interpretationOf library companyDisallowanceCode companyDisallowancePlan
      .companyDisallowance .companyDisallowance companyDisallowance_every_paragraph (.us269 lossTakeover)
  | .tax24431 => interpretationOf library companyDisallowanceCode companyDisallowancePlan
      .companyDisallowance .companyDisallowance companyDisallowance_every_paragraph (.tax24431 lossTakeover)
  | .us271 => interpretationOf library companyDisallowanceCode companyDisallowancePlan
      .companyDisallowance .companyDisallowance companyDisallowance_every_paragraph (.us271 (campaignGoods 30000))
  | .tax24434 => interpretationOf library companyDisallowanceCode companyDisallowancePlan
      .companyDisallowance .companyDisallowance companyDisallowance_every_paragraph (.tax24434 (campaignGoods 30000))
  | .us279 => interpretationOf library companyDisallowanceCode companyDisallowancePlan
      .companyDisallowance .companyDisallowance companyDisallowance_every_paragraph (.us279 sharesFellTo499)
  | .tax24438 => interpretationOf library companyDisallowanceCode companyDisallowancePlan
      .companyDisallowance .companyDisallowance companyDisallowance_every_paragraph (.tax24438 sharesFellTo499)
  | .us291 => interpretationOf library companyDisallowanceCode companyDisallowancePlan
      .companyDisallowance .companyDisallowance companyDisallowance_every_paragraph (.us291 drillingExpense)
  | .tax24449 => interpretationOf library companyDisallowanceCode companyDisallowancePlan
      .companyDisallowance .companyDisallowance companyDisallowance_every_paragraph (.tax24449 drillingExpense)
  | .tax24422 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax24422 ⟨true,.mining,true,4000⟩)
  | .tax24422z3 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax24422z3 (fabricatorCosts 1))
  | .tax17563z51 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax17563z51 (fabricatorCosts 0))
  | .tax17282 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax17282 relatedCourtCosts)
  | .tax24436z1 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax24436z1 relatedCourtCosts)
  | .tax17274 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax17274 (rentalCostsCA false))
  | .tax24436z5 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax24436z5 (rentalCostsCA true))
  | .tax24440 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax24440 researchCurrentCA)
  | .tax24442 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax24442 ⟨true,10000,6000,0,100000⟩)
  | .tax17299z9 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax17299z9 (rentalCostsCA false))
  | .tax24448 => interpretationOf library stateDisallowedItemsCode stateDisallowedItemsPlan
      .stateDisallowedItems .stateDisallowedItems stateDisallowedItems_every_paragraph (.tax24448 (rentalCostsCA true))
  | .tax25101 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25101 ⟨true,50000,9000,true,true⟩)
  | .tax25101z3 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25101z3 flightWithDelay)
  | .tax25106z5 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25106z5 TaxLaw.CompanyGroupLaw.action)
  | .tax25107 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25107 ⟨⟨.commercial true true,true,true⟩,true,true,58000,15500⟩)
  | .tax25120 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25120 (TaxLaw.CompanyGroupLaw.treasury false,TaxLaw.CompanyGroupLaw.market true))
  | .tax25124 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25124 borrowedEquipment)
  | .tax25125 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25125 (TaxLaw.Multistate.holding 500001))
  | .tax25127 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25127 patentPortion)
  | .tax25128 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25128 (TaxLaw.CompanyGroupLaw.bankYear 2025,2))
  | .tax25128z9 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25128z9 ⟨⟨2,3⟩,⟨1,1⟩,.elimination⟩)
  | .tax25133 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25133 (TaxLaw.CompanyGroupLaw.travels false))
  | .tax25135 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25135 (2025,TaxLaw.CompanyGroupLaw.goodsOut true))
  | .tax25136 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25136 serviceInTwoMarkets)
  | .tax25136z1 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25136z1 (TaxLaw.CompanyGroupLaw.networkExample 100000000))
  | .tax25137 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25137 ⟨true,true,.additionalFactors,true,false,some "utility"⟩)
  | .tax25140 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25140 ⟨2514000,900,true⟩)
  | .tax25141 => interpretationOf library whereGroupIncomeGoesCode whereGroupIncomeGoesPlan
      .whereGroupIncomeGoes .whereGroupIncomeGoes whereGroupIncomeGoes_every_paragraph (.tax25141 (TaxLaw.MembersLaw.licensedClub 40000))
  | .tax25110 => interpretationOf library foreignCombinedReportCode foreignCombinedReportPlan
      .foreignCombinedReport .foreignCombinedReport foreignCombinedReport_every_paragraph (.tax25110 (internationalItem 1500))
  | .tax25111 => interpretationOf library foreignCombinedReportCode foreignCombinedReportPlan
      .foreignCombinedReport .foreignCombinedReport foreignCombinedReport_every_paragraph (.tax25111 (TaxLaw.CompanyGroupLaw.renewedContract 89))
  | .tax25111z1 => interpretationOf library foreignCombinedReportCode foreignCombinedReportPlan
      .foreignCombinedReport .foreignCombinedReport foreignCombinedReport_every_paragraph (.tax25111z1 ⟨true,19940101,true,19941101,false⟩)
  | .tax25112 => interpretationOf library foreignCombinedReportCode foreignCombinedReportPlan
      .foreignCombinedReport .foreignCombinedReport foreignCombinedReport_every_paragraph (.tax25112 (federalDocuments 90))
  | .tax25113 => interpretationOf library foreignCombinedReportCode foreignCombinedReportPlan
      .foreignCombinedReport .foreignCombinedReport foreignCombinedReport_every_paragraph (.tax25113 (parentReturn 5001))
  | .tax25114 => interpretationOf library foreignCombinedReportCode foreignCombinedReportPlan
      .foreignCombinedReport .foreignCombinedReport foreignCombinedReport_every_paragraph (.tax25114 (TaxLaw.CompanyGroupLaw.review482 .detailAdjustment false))

def catalog : List Code := [
  .tax18415, .tax18417, .tax24941z5, .tax24942, .tax24943,
  .tax24944, .tax24945, .tax24947, .tax24949z1, .tax24949z2,
  .tax24949z5, .tax24952, .tax18032, .tax24953, .tax18041z5,
  .tax24955, .tax24343, .tax24343z1, .tax17201z2, .tax24343z2,
  .tax17269, .tax24343z5, .tax24344z5, .tax17224, .tax24345,
  .tax24346, .tax24347, .tax24348, .tax24349, .tax24349z1,
  .tax24350, .tax24352z5, .tax24353, .tax24354z1, .tax24356,
  .tax24356z1, .tax24357, .tax24357z1, .tax24357z2, .tax24357z4,
  .tax24357z7, .tax24357z8, .tax24357z9, .tax24357z10, .tax24358,
  .tax24359, .tax24359z1, .tax24360, .tax24361, .tax24362,
  .tax24363z5, .tax24365, .tax24368z1, .tax17279z4, .tax24369z4,
  .tax24372z3, .tax24372z5, .tax24377, .tax24382, .tax24383,
  .tax24404, .tax24405, .tax24406, .tax24406z5, .tax24414,
  .tax17278, .tax24415, .us269, .tax24431, .us271,
  .tax24434, .us279, .tax24438, .us291, .tax24449,
  .tax24422, .tax24422z3, .tax17563z51, .tax17282, .tax24436z1,
  .tax17274, .tax24436z5, .tax24440, .tax24442, .tax17299z9,
  .tax24448, .tax25101, .tax25101z3, .tax25106z5, .tax25107,
  .tax25120, .tax25124, .tax25125, .tax25127, .tax25128,
  .tax25128z9, .tax25133, .tax25135, .tax25136, .tax25136z1,
  .tax25137, .tax25140, .tax25141, .tax25110, .tax25111,
  .tax25111z1, .tax25112, .tax25113, .tax25114]
end TaxLaw.CorporateEarningsReplacementInCaliforniaLaw
