import TaxLaw.IncomeDeductionsFamilyContributionsRules
namespace TaxLaw.IncomeDeductionsFamilyContributionsLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def familyContributionsCode : IndividualSavingsDeductionsFacts → Code
  | .secUS_216 .. => .secUS_216
  | .secUS_219 .. => .secUS_219
  | .secUS_220 .. => .secUS_220
  | .secUS_221 .. => .secUS_221

theorem familyContributions_every_paragraph (x : IndividualSavingsDeductionsFacts) :
    coveredRows (familyContributionsPlan x) (familyContributionsCode x).words ∧
    consequence ⟨familyContributionsCode x,some true,.familyContributions x⟩ = .effect (.familyContributions (decidePlan (familyContributionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def currentCostsCode : CostsThroughPlacementFacts → Code
  | .secUS_263 .. => .secUS_263
  | .secUS_263A .. => .secUS_263A
  | .secUS_277 .. => .secUS_277
  | .secUS_280B .. => .secUS_280B
  | .secUS_280H .. => .secUS_280H
  | .secUS_280F .. => .secUS_280F

theorem currentCosts_every_paragraph (x : CostsThroughPlacementFacts) :
    coveredRows (currentCostsPlan x) (currentCostsCode x).words ∧
    consequence ⟨currentCostsCode x,some true,.currentCosts x⟩ = .effect (.currentCosts (decidePlan (currentCostsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deductionLinksCode : RestrictionsOnDeductionsFacts → Code
  | .secUS_265 .. => .secUS_265
  | .secUS_267 .. => .secUS_267

theorem deductionLinks_every_paragraph (x : RestrictionsOnDeductionsFacts) :
    coveredRows (deductionLinksPlan x) (deductionLinksCode x).words ∧
    consequence ⟨deductionLinksCode x,some true,.deductionLinks x⟩ = .effect (.deductionLinks (decidePlan (deductionLinksPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dependentProgramsCode : FamilyEducationProgramsFacts → Code
  | .secUS_529 .. => .secUS_529
  | .secUS_529A .. => .secUS_529A
  | .secUS_530 .. => .secUS_530

theorem dependentPrograms_every_paragraph (x : FamilyEducationProgramsFacts) :
    coveredRows (dependentProgramsPlan x) (dependentProgramsCode x).words ∧
    consequence ⟨dependentProgramsCode x,some true,.dependentPrograms x⟩ = .effect (.dependentPrograms (decidePlan (dependentProgramsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def trustOwnersCode : AllocationAmongOwnersFacts → Code
  | .secUS_672 .. => .secUS_672
  | .secUS_673 .. => .secUS_673
  | .secUS_674 .. => .secUS_674
  | .secUS_675 .. => .secUS_675
  | .secUS_676 .. => .secUS_676
  | .secUS_677 .. => .secUS_677
  | .secUS_678 .. => .secUS_678
  | .secUS_679 .. => .secUS_679

theorem trustOwners_every_paragraph (x : AllocationAmongOwnersFacts) :
    coveredRows (trustOwnersPlan x) (trustOwnersCode x).words ∧
    consequence ⟨trustOwnersCode x,some true,.trustOwners x⟩ = .effect (.trustOwners (decidePlan (trustOwnersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def fiduciaryIncomeCode : TaxOnSeparateTrustsFacts → Code
  | .secUS_641 .. => .secUS_641
  | .secUS_642 .. => .secUS_642
  | .secUS_643 .. => .secUS_643
  | .secUS_651 .. => .secUS_651
  | .secUS_652 .. => .secUS_652
  | .secUS_661 .. => .secUS_661
  | .secUS_662 .. => .secUS_662

theorem fiduciaryIncome_every_paragraph (x : TaxOnSeparateTrustsFacts) :
    coveredRows (fiduciaryIncomePlan x) (fiduciaryIncomeCode x).words ∧
    consequence ⟨fiduciaryIncomeCode x,some true,.fiduciaryIncome x⟩ = .effect (.fiduciaryIncome (decidePlan (fiduciaryIncomePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def trustDistributionsCode : PastDistributionsAndRemaindersFacts → Code
  | .secUS_646 .. => .secUS_646
  | .secUS_664 .. => .secUS_664
  | .secUS_665 .. => .secUS_665
  | .secUS_666 .. => .secUS_666
  | .secUS_667 .. => .secUS_667
  | .secUS_668 .. => .secUS_668
  | .secUS_691 .. => .secUS_691

theorem trustDistributions_every_paragraph (x : PastDistributionsAndRemaindersFacts) :
    coveredRows (trustDistributionsPlan x) (trustDistributionsCode x).words ∧
    consequence ⟨trustDistributionsCode x,some true,.trustDistributions x⟩ = .effect (.trustDistributions (decidePlan (trustDistributionsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def successiveBasisCode : PropertyBasisToSaleFacts → Code
  | .secUS_1001 .. => .secUS_1001
  | .secUS_1011 .. => .secUS_1011
  | .secUS_1012 .. => .secUS_1012
  | .secUS_1014 .. => .secUS_1014
  | .secUS_1015 .. => .secUS_1015
  | .secUS_1016 .. => .secUS_1016
  | .secUS_1017 .. => .secUS_1017
  | .secUS_1023 .. => .secUS_1023
  | .secUS_1040 .. => .secUS_1040
  | .secUS_1041 .. => .secUS_1041

theorem successiveBasis_every_paragraph (x : PropertyBasisToSaleFacts) :
    coveredRows (successiveBasisPlan x) (successiveBasisCode x).words ∧
    consequence ⟨successiveBasisCode x,some true,.successiveBasis x⟩ = .effect (.successiveBasis (decidePlan (successiveBasisPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def saleAndReplacementCode : AssetAndSalesRulesFacts → Code
  | .secUS_1033 .. => .secUS_1033
  | .secUS_1038 .. => .secUS_1038
  | .secUS_1055 .. => .secUS_1055
  | .secUS_1058 .. => .secUS_1058
  | .secUS_1059A .. => .secUS_1059A
  | .secUS_1060 .. => .secUS_1060
  | .secUS_1063 .. => .secUS_1063
  | .secUS_1043 .. => .secUS_1043
  | .secUS_1061 .. => .secUS_1061
  | .secUS_1062 .. => .secUS_1062

theorem saleAndReplacement_every_paragraph (x : AssetAndSalesRulesFacts) :
    coveredRows (saleAndReplacementPlan x) (saleAndReplacementCode x).words ∧
    consequence ⟨saleAndReplacementCode x,some true,.saleAndReplacement x⟩ = .effect (.saleAndReplacement (decidePlan (saleAndReplacementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def dividendsAndEmployeesCode : InterestInBusinessStockFacts → Code
  | .secUS_1042 .. => .secUS_1042
  | .secUS_1059 .. => .secUS_1059

theorem dividendsAndEmployees_every_paragraph (x : InterestInBusinessStockFacts) :
    coveredRows (dividendsAndEmployeesPlan x) (dividendsAndEmployeesCode x).words ∧
    consequence ⟨dividendsAndEmployeesCode x,some true,.dividendsAndEmployees x⟩ = .effect (.dividendsAndEmployees (decidePlan (dividendsAndEmployeesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deferringShareLossCode : SecuritiesAndProtectionFacts → Code
  | .secUS_1091 .. => .secUS_1091
  | .secUS_1092 .. => .secUS_1092

theorem deferringShareLoss_every_paragraph (x : SecuritiesAndProtectionFacts) :
    coveredRows (deferringShareLossPlan x) (deferringShareLossCode x).words ∧
    consequence ⟨deferringShareLossCode x,some true,.deferringShareLoss x⟩ = .effect (.deferringShareLoss (decidePlan (deferringShareLossPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def lossThroughYearsCode : CapitalLossDeductionsFacts → Code
  | .secUS_1211 .. => .secUS_1211
  | .secUS_1212 .. => .secUS_1212
  | .secUS_1221 .. => .secUS_1221
  | .secUS_1222 .. => .secUS_1222
  | .secUS_1223 .. => .secUS_1223

theorem lossThroughYears_every_paragraph (x : CapitalLossDeductionsFacts) :
    coveredRows (lossThroughYearsPlan x) (lossThroughYearsCode x).words ∧
    consequence ⟨lossThroughYearsCode x,some true,.lossThroughYears x⟩ = .effect (.lossThroughYears (decidePlan (lossThroughYearsPlan x))) := by
  cases x with
  | secUS_1211 y => exact ⟨⟨rfl,rfl⟩,rfl⟩
  | secUS_1212 y => cases y <;> exact ⟨⟨rfl,rfl⟩,rfl⟩
  | secUS_1221 y => exact ⟨⟨rfl,rfl⟩,rfl⟩
  | secUS_1222 y => exact ⟨⟨rfl,rfl⟩,rfl⟩
  | secUS_1223 y => exact ⟨⟨rfl,rfl⟩,rfl⟩

def propertyOfBusinessCode : DispositionAssetCharacterFacts → Code
  | .secUS_1231 .. => .secUS_1231
  | .secUS_1235 .. => .secUS_1235
  | .secUS_1236 .. => .secUS_1236
  | .secUS_1237 .. => .secUS_1237
  | .secUS_1239 .. => .secUS_1239
  | .secUS_1242 .. => .secUS_1242
  | .secUS_1243 .. => .secUS_1243
  | .secUS_1244 .. => .secUS_1244
  | .secUS_1249 .. => .secUS_1249
  | .secUS_1253 .. => .secUS_1253

theorem propertyOfBusiness_every_paragraph (x : DispositionAssetCharacterFacts) :
    coveredRows (propertyOfBusinessPlan x) (propertyOfBusinessCode x).words ∧
    consequence ⟨propertyOfBusinessCode x,some true,.propertyOfBusiness x⟩ = .effect (.propertyOfBusiness (decidePlan (propertyOfBusinessPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def costPreviouslyOrdinaryCode : DepreciationAcrossSalesFacts → Code
  | .secUS_1245 .. => .secUS_1245
  | .secUS_1248 .. => .secUS_1248
  | .secUS_1250 .. => .secUS_1250
  | .secUS_1252 .. => .secUS_1252
  | .secUS_1254 .. => .secUS_1254
  | .secUS_1255 .. => .secUS_1255
  | .secUS_1257 .. => .secUS_1257

theorem costPreviouslyOrdinary_every_paragraph (x : DepreciationAcrossSalesFacts) :
    coveredRows (costPreviouslyOrdinaryPlan x) (costPreviouslyOrdinaryCode x).words ∧
    consequence ⟨costPreviouslyOrdinaryCode x,some true,.costPreviouslyOrdinary x⟩ = .effect (.costPreviouslyOrdinary (decidePlan (costPreviouslyOrdinaryPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def annualEmploymentCode : SelfEmploymentAndWagesFacts → Code
  | .secUS_1401 .. => .secUS_1401
  | .secUS_1402 .. => .secUS_1402

theorem annualEmployment_every_paragraph (x : SelfEmploymentAndWagesFacts) :
    coveredRows (annualEmploymentPlan x) (annualEmploymentCode x).words ∧
    consequence ⟨annualEmploymentCode x,some true,.annualEmployment x⟩ = .effect (.annualEmployment (decidePlan (annualEmploymentPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def testamentaryChargesCode : BequestsAndExpensesFacts → Code
  | .secUS_2053 .. => .secUS_2053
  | .secUS_2055 .. => .secUS_2055
  | .secUS_2058 .. => .secUS_2058
  | .secUS_2522 .. => .secUS_2522

theorem testamentaryCharges_every_paragraph (x : BequestsAndExpensesFacts) :
    coveredRows (testamentaryChargesPlan x) (testamentaryChargesCode x).words ∧
    consequence ⟨testamentaryChargesCode x,some true,.testamentaryCharges x⟩ = .effect (.testamentaryCharges (decidePlan (testamentaryChargesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def maritalEventsCode : TrustThroughSurvivorFacts → Code
  | .secUS_2056 .. => .secUS_2056
  | .secUS_2523 .. => .secUS_2523
  | .secUS_2056A .. => .secUS_2056A

theorem maritalEvents_every_paragraph (x : TrustThroughSurvivorFacts) :
    coveredRows (maritalEventsPlan x) (maritalEventsCode x).words ∧
    consequence ⟨maritalEventsCode x,some true,.maritalEvents x⟩ = .effect (.maritalEvents (decidePlan (maritalEventsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def currentGiftsCode : SplitAndAnnualGiftsFacts → Code
  | .secUS_2501 .. => .secUS_2501
  | .secUS_2502 .. => .secUS_2502
  | .secUS_2503 .. => .secUS_2503
  | .secUS_2504 .. => .secUS_2504
  | .secUS_2505 .. => .secUS_2505
  | .secUS_2511 .. => .secUS_2511
  | .secUS_2512 .. => .secUS_2512
  | .secUS_2513 .. => .secUS_2513

theorem currentGifts_every_paragraph (x : SplitAndAnnualGiftsFacts) :
    coveredRows (currentGiftsPlan x) (currentGiftsCode x).words ∧
    consequence ⟨currentGiftsCode x,some true,.currentGifts x⟩ = .effect (.currentGifts (decidePlan (currentGiftsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def decedentSitusCode : AbroadEstateAccountsFacts → Code
  | .secUS_2101 .. => .secUS_2101
  | .secUS_2102 .. => .secUS_2102
  | .secUS_2104 .. => .secUS_2104
  | .secUS_2105 .. => .secUS_2105
  | .secUS_2106 .. => .secUS_2106
  | .secUS_2107 .. => .secUS_2107
  | .secUS_2108 .. => .secUS_2108

theorem decedentSitus_every_paragraph (x : AbroadEstateAccountsFacts) :
    coveredRows (decedentSitusPlan x) (decedentSitusCode x).words ∧
    consequence ⟨decedentSitusCode x,some true,.decedentSitus x⟩ = .effect (.decedentSitus (decidePlan (decedentSitusPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def paidTransfersCode : TransferRecoveryClausesFacts → Code
  | .secUS_2201 .. => .secUS_2201
  | .secUS_2204 .. => .secUS_2204
  | .secUS_2207A .. => .secUS_2207A
  | .secUS_2207B .. => .secUS_2207B

theorem paidTransfers_every_paragraph (x : TransferRecoveryClausesFacts) :
    coveredRows (paidTransfersPlan x) (paidTransfersCode x).words ∧
    consequence ⟨paidTransfersCode x,some true,.paidTransfers x⟩ = .effect (.paidTransfers (decidePlan (paidTransfersPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .secUS_216 => interpretationOf library familyContributionsCode familyContributionsPlan
      .familyContributions .familyContributions familyContributions_every_paragraph (.secUS_216 (shareHousing216))
  | .secUS_219 => interpretationOf library familyContributionsCode familyContributionsPlan
      .familyContributions .familyContributions familyContributions_every_paragraph (.secUS_219 (activeIRA 90999))
  | .secUS_220 => interpretationOf library familyContributionsCode familyContributionsPlan
      .familyContributions .familyContributions familyContributions_every_paragraph (.secUS_220 (archerMedical 2025))
  | .secUS_221 => interpretationOf library familyContributionsCode familyContributionsPlan
      .familyContributions .familyContributions familyContributions_every_paragraph (.secUS_221 (interestExample))
  | .secUS_263 => interpretationOf library currentCostsCode currentCostsPlan
      .currentCosts .currentCosts currentCosts_every_paragraph (.secUS_263 (closeExample263))
  | .secUS_263A => interpretationOf library currentCostsCode currentCostsPlan
      .currentCosts .currentCosts currentCosts_every_paragraph (.secUS_263A (oneFactory 2025))
  | .secUS_277 => interpretationOf library currentCostsCode currentCostsPlan
      .currentCosts .currentCosts currentCosts_every_paragraph (.secUS_277 (membershipExample))
  | .secUS_280B => interpretationOf library currentCostsCode currentCostsPlan
      .currentCosts .currentCosts currentCosts_every_paragraph (.secUS_280B (siteBeforeHousing))
  | .secUS_280H => interpretationOf library currentCostsCode currentCostsPlan
      .currentCosts .currentCosts currentCosts_every_paragraph (.secUS_280H (deferralExample))
  | .secUS_280F => interpretationOf library currentCostsCode currentCostsPlan
      .currentCosts .currentCosts currentCosts_every_paragraph (.secUS_280F (car463 4000))
  | .secUS_265 => interpretationOf library deductionLinksCode deductionLinksPlan
      .deductionLinks .deductionLinks deductionLinks_every_paragraph (.secUS_265 (pooledExpense265 2010))
  | .secUS_267 => interpretationOf library deductionLinksCode deductionLinksPlan
      .deductionLinks .deductionLinks deductionLinks_every_paragraph (.secUS_267 (partnerAndFamily267 500))
  | .secUS_529 => interpretationOf library dependentProgramsCode dependentProgramsPlan
      .dependentPrograms .dependentPrograms dependentPrograms_every_paragraph (.secUS_529 (childCurriculum 2026))
  | .secUS_529A => interpretationOf library dependentProgramsCode dependentProgramsPlan
      .dependentPrograms .dependentPrograms dependentPrograms_every_paragraph (.secUS_529A (workingABLE 45 2026))
  | .secUS_530 => interpretationOf library dependentProgramsCode dependentProgramsPlan
      .dependentPrograms .dependentPrograms dependentPrograms_every_paragraph (.secUS_530 (splitEducation 5000))
  | .secUS_672 => interpretationOf library trustOwnersCode trustOwnersPlan
      .trustOwners .trustOwners trustOwners_every_paragraph (.secUS_672 ({holderExample 5000 with marriedAtCreation:=true}))
  | .secUS_673 => interpretationOf library trustOwnersCode trustOwnersPlan
      .trustOwners .trustOwners trustOwners_every_paragraph (.secUS_673 (holderExample 5001))
  | .secUS_674 => interpretationOf library trustOwnersCode trustOwnersPlan
      .trustOwners .trustOwners trustOwners_every_paragraph (.secUS_674 ({holderExample 5000 with base:=TrustIncome.interested 5000 3}))
  | .secUS_675 => interpretationOf library trustOwnersCode trustOwnersPlan
      .trustOwners .trustOwners trustOwners_every_paragraph (.secUS_675 ({holderExample 5000 with base:={TrustIncome.interested 5000 with admin:=⟨false,true,false,false,false,false,false⟩}}))
  | .secUS_676 => interpretationOf library trustOwnersCode trustOwnersPlan
      .trustOwners .trustOwners trustOwners_every_paragraph (.secUS_676 ({holderExample 5000 with base:={TrustIncome.interested 5000 with revestByGrantorOrNonadverse:=true}}))
  | .secUS_677 => interpretationOf library trustOwnersCode trustOwnersPlan
      .trustOwners .trustOwners trustOwners_every_paragraph (.secUS_677 ({holderExample 5000 with base:={TrustIncome.interested 5000 with currentSupportOfAnotherActuallyPaid:=8000}}))
  | .secUS_678 => interpretationOf library trustOwnersCode trustOwnersPlan
      .trustOwners .trustOwners trustOwners_every_paragraph (.secUS_678 (holderExample 5000))
  | .secUS_679 => interpretationOf library trustOwnersCode trustOwnersPlan
      .trustOwners .trustOwners trustOwners_every_paragraph (.secUS_679 (becameAmerican 1))
  | .secUS_641 => interpretationOf library fiduciaryIncomeCode fiduciaryIncomePlan
      .fiduciaryIncome .fiduciaryIncome fiduciaryIncome_every_paragraph (.secUS_641 (taxableToFamily false))
  | .secUS_642 => interpretationOf library fiduciaryIncomeCode fiduciaryIncomePlan
      .fiduciaryIncome .fiduciaryIncome fiduciaryIncome_every_paragraph (.secUS_642 (unadministered))
  | .secUS_643 => interpretationOf library fiduciaryIncomeCode fiduciaryIncomePlan
      .fiduciaryIncome .fiduciaryIncome fiduciaryIncome_every_paragraph (.secUS_643 ((taxableToFamily false).ledger))
  | .secUS_651 => interpretationOf library fiduciaryIncomeCode fiduciaryIncomePlan
      .fiduciaryIncome .fiduciaryIncome fiduciaryIncome_every_paragraph (.secUS_651 (taxableToFamily true))
  | .secUS_652 => interpretationOf library fiduciaryIncomeCode fiduciaryIncomePlan
      .fiduciaryIncome .fiduciaryIncome fiduciaryIncome_every_paragraph (.secUS_652 (taxableToFamily true))
  | .secUS_661 => interpretationOf library fiduciaryIncomeCode fiduciaryIncomePlan
      .fiduciaryIncome .fiduciaryIncome fiduciaryIncome_every_paragraph (.secUS_661 (taxableToFamily false))
  | .secUS_662 => interpretationOf library fiduciaryIncomeCode fiduciaryIncomePlan
      .fiduciaryIncome .fiduciaryIncome fiduciaryIncome_every_paragraph (.secUS_662 (taxableToFamily false))
  | .secUS_646 => interpretationOf library trustDistributionsCode trustDistributionsPlan
      .trustDistributions .trustDistributions trustDistributions_every_paragraph (.secUS_646 (tribalTrust false))
  | .secUS_664 => interpretationOf library trustDistributionsCode trustDistributionsPlan
      .trustDistributions .trustDistributions trustDistributions_every_paragraph (.secUS_664 (laterUnitrust))
  | .secUS_665 => interpretationOf library trustDistributionsCode trustDistributionsPlan
      .trustDistributions .trustDistributions trustDistributions_every_paragraph (.secUS_665 (priorDistributions))
  | .secUS_666 => interpretationOf library trustDistributionsCode trustDistributionsPlan
      .trustDistributions .trustDistributions trustDistributions_every_paragraph (.secUS_666 (priorDistributions))
  | .secUS_667 => interpretationOf library trustDistributionsCode trustDistributionsPlan
      .trustDistributions .trustDistributions trustDistributions_every_paragraph (.secUS_667 (priorDistributions))
  | .secUS_668 => interpretationOf library trustDistributionsCode trustDistributionsPlan
      .trustDistributions .trustDistributions trustDistributions_every_paragraph (.secUS_668 (priorDistributions))
  | .secUS_691 => interpretationOf library trustDistributionsCode trustDistributionsPlan
      .trustDistributions .trustDistributions trustDistributions_every_paragraph (.secUS_691 (cancelledByDeath true))
  | .secUS_1001 => interpretationOf library successiveBasisCode successiveBasisPlan
      .successiveBasis .successiveBasis successiveBasis_every_paragraph (.secUS_1001 (saleAfterGift 8000))
  | .secUS_1011 => interpretationOf library successiveBasisCode successiveBasisPlan
      .successiveBasis .successiveBasis successiveBasis_every_paragraph (.secUS_1011 (adjustedVehicle))
  | .secUS_1012 => interpretationOf library successiveBasisCode successiveBasisPlan
      .successiveBasis .successiveBasis successiveBasis_every_paragraph (.secUS_1012 (adjustedVehicle))
  | .secUS_1014 => interpretationOf library successiveBasisCode successiveBasisPlan
      .successiveBasis .successiveBasis successiveBasis_every_paragraph (.secUS_1014 (halfUponDeath 500000))
  | .secUS_1015 => interpretationOf library successiveBasisCode successiveBasisPlan
      .successiveBasis .successiveBasis successiveBasis_every_paragraph (.secUS_1015 (unappreciatedGift))
  | .secUS_1016 => interpretationOf library successiveBasisCode successiveBasisPlan
      .successiveBasis .successiveBasis successiveBasis_every_paragraph (.secUS_1016 (lowWear))
  | .secUS_1017 => interpretationOf library successiveBasisCode successiveBasisPlan
      .successiveBasis .successiveBasis successiveBasis_every_paragraph (.secUS_1017 (consumedDebt))
  | .secUS_1023 => interpretationOf library successiveBasisCode successiveBasisPlan
      .successiveBasis .successiveBasis successiveBasis_every_paragraph (.secUS_1023 (true))
  | .secUS_1040 => interpretationOf library successiveBasisCode successiveBasisPlan
      .successiveBasis .successiveBasis successiveBasis_every_paragraph (.secUS_1040 (specializedInterest))
  | .secUS_1041 => interpretationOf library successiveBasisCode successiveBasisPlan
      .successiveBasis .successiveBasis successiveBasis_every_paragraph (.secUS_1041 (postDivorce))
  | .secUS_1033 => interpretationOf library saleAndReplacementCode saleAndReplacementPlan
      .saleAndReplacement .saleAndReplacement saleAndReplacement_every_paragraph (.secUS_1033 (stockAfterTaking 2027))
  | .secUS_1038 => interpretationOf library saleAndReplacementCode saleAndReplacementPlan
      .saleAndReplacement .saleAndReplacement saleAndReplacement_every_paragraph (.secUS_1038 (sellerAfterDefault))
  | .secUS_1055 => interpretationOf library saleAndReplacementCode saleAndReplacementPlan
      .saleAndReplacement .saleAndReplacement saleAndReplacement_every_paragraph (.secUS_1055 (lease1055))
  | .secUS_1058 => interpretationOf library saleAndReplacementCode saleAndReplacementPlan
      .saleAndReplacement .saleAndReplacement saleAndReplacement_every_paragraph (.secUS_1058 (returnedStock))
  | .secUS_1059A => interpretationOf library saleAndReplacementCode saleAndReplacementPlan
      .saleAndReplacement .saleAndReplacement saleAndReplacement_every_paragraph (.secUS_1059A (importsCost))
  | .secUS_1060 => interpretationOf library saleAndReplacementCode saleAndReplacementPlan
      .saleAndReplacement .saleAndReplacement saleAndReplacement_every_paragraph (.secUS_1060 (purchasedTrade true))
  | .secUS_1063 => interpretationOf library saleAndReplacementCode saleAndReplacementPlan
      .saleAndReplacement .saleAndReplacement saleAndReplacement_every_paragraph (.secUS_1063 (true))
  | .secUS_1043 => interpretationOf library saleAndReplacementCode saleAndReplacementPlan
      .saleAndReplacement .saleAndReplacement saleAndReplacement_every_paragraph (.secUS_1043 (divestingByOrder))
  | .secUS_1061 => interpretationOf library saleAndReplacementCode saleAndReplacementPlan
      .saleAndReplacement .saleAndReplacement saleAndReplacement_every_paragraph (.secUS_1061 (partnerOnExit 3))
  | .secUS_1062 => interpretationOf library saleAndReplacementCode saleAndReplacementPlan
      .saleAndReplacement .saleAndReplacement saleAndReplacement_every_paragraph (.secUS_1062 (farmSettlement 20260101))
  | .secUS_1042 => interpretationOf library dividendsAndEmployeesCode dividendsAndEmployeesPlan
      .dividendsAndEmployees .dividendsAndEmployees dividendsAndEmployees_every_paragraph (.secUS_1042 (stockAfterESOP .sale))
  | .secUS_1059 => interpretationOf library dividendsAndEmployeesCode dividendsAndEmployeesPlan
      .dividendsAndEmployees .dividendsAndEmployees dividendsAndEmployees_every_paragraph (.secUS_1059 (commonDividends 0))
  | .secUS_1091 => interpretationOf library deferringShareLossCode deferringShareLossPlan
      .deferringShareLoss .deferringShareLoss deferringShareLoss_every_paragraph (.secUS_1091 (repurchasedShares))
  | .secUS_1092 => interpretationOf library deferringShareLossCode deferringShareLossPlan
      .deferringShareLoss .deferringShareLoss deferringShareLoss_every_paragraph (.secUS_1092 (offsetShareFile 1))
  | .secUS_1211 => interpretationOf library lossThroughYearsCode lossThroughYearsPlan
      .lossThroughYears .lossThroughYears lossThroughYears_every_paragraph (.secUS_1211 (lossAfterTransfer 6000 3))
  | .secUS_1212 => interpretationOf library lossThroughYearsCode lossThroughYearsPlan
      .lossThroughYears .lossThroughYears lossThroughYears_every_paragraph (.secUS_1212 (threeContractYears))
  | .secUS_1221 => interpretationOf library lossThroughYearsCode lossThroughYearsPlan
      .lossThroughYears .lossThroughYears lossThroughYears_every_paragraph (.secUS_1221 (plainSecurity))
  | .secUS_1222 => interpretationOf library lossThroughYearsCode lossThroughYearsPlan
      .lossThroughYears .lossThroughYears lossThroughYears_every_paragraph (.secUS_1222 (lossAfterTransfer 6000 4))
  | .secUS_1223 => interpretationOf library lossThroughYearsCode lossThroughYearsPlan
      .lossThroughYears .lossThroughYears lossThroughYears_every_paragraph (.secUS_1223 (afterOneYear 4))
  | .secUS_1231 => interpretationOf library propertyOfBusinessCode propertyOfBusinessPlan
      .propertyOfBusiness .propertyOfBusiness propertyOfBusiness_every_paragraph (.secUS_1231 (businessHistory 24))
  | .secUS_1235 => interpretationOf library propertyOfBusinessCode propertyOfBusinessPlan
      .propertyOfBusiness .propertyOfBusiness propertyOfBusiness_every_paragraph (.secUS_1235 (TaxLaw.AssetCharacterLaw.owns 249))
  | .secUS_1236 => interpretationOf library propertyOfBusinessCode propertyOfBusinessPlan
      .propertyOfBusiness .propertyOfBusiness propertyOfBusiness_every_paragraph (.secUS_1236 (TaxLaw.AssetCharacterLaw.floor 8))
  | .secUS_1237 => interpretationOf library propertyOfBusinessCode propertyOfBusinessPlan
      .propertyOfBusiness .propertyOfBusiness propertyOfBusiness_every_paragraph (.secUS_1237 (finalSubdivision false))
  | .secUS_1239 => interpretationOf library propertyOfBusinessCode propertyOfBusinessPlan
      .propertyOfBusiness .propertyOfBusiness propertyOfBusiness_every_paragraph (.secUS_1239 (TaxLaw.AssetCharacterLaw.application 501))
  | .secUS_1242 => interpretationOf library propertyOfBusinessCode propertyOfBusinessPlan
      .propertyOfBusiness .propertyOfBusiness propertyOfBusiness_every_paragraph (.secUS_1242 ({losingShares false with sbicStock:=true}))
  | .secUS_1243 => interpretationOf library propertyOfBusinessCode propertyOfBusinessPlan
      .propertyOfBusiness .propertyOfBusiness propertyOfBusiness_every_paragraph (.secUS_1243 ({losingShares false with sbicExercisedQualifyingConversion:=true}))
  | .secUS_1244 => interpretationOf library propertyOfBusinessCode propertyOfBusinessPlan
      .propertyOfBusiness .propertyOfBusiness propertyOfBusiness_every_paragraph (.secUS_1244 (losingShares false))
  | .secUS_1249 => interpretationOf library propertyOfBusinessCode propertyOfBusinessPlan
      .propertyOfBusiness .propertyOfBusiness propertyOfBusiness_every_paragraph (.secUS_1249 (technologyPaidAbroad))
  | .secUS_1253 => interpretationOf library propertyOfBusinessCode propertyOfBusinessPlan
      .propertyOfBusiness .propertyOfBusiness propertyOfBusiness_every_paragraph (.secUS_1253 (TaxLaw.AssetCharacterLaw.franchise))
  | .secUS_1245 => interpretationOf library costPreviouslyOrdinaryCode costPreviouslyOrdinaryPlan
      .costPreviouslyOrdinary .costPreviouslyOrdinary costPreviouslyOrdinary_every_paragraph (.secUS_1245 (recaptureMachine))
  | .secUS_1248 => interpretationOf library costPreviouslyOrdinaryCode costPreviouslyOrdinaryPlan
      .costPreviouslyOrdinary .costPreviouslyOrdinary costPreviouslyOrdinary_every_paragraph (.secUS_1248 (stockSaleOverseas true))
  | .secUS_1250 => interpretationOf library costPreviouslyOrdinaryCode costPreviouslyOrdinaryPlan
      .costPreviouslyOrdinary .costPreviouslyOrdinary costPreviouslyOrdinary_every_paragraph (.secUS_1250 (rentAndReplace 85))
  | .secUS_1252 => interpretationOf library costPreviouslyOrdinaryCode costPreviouslyOrdinaryPlan
      .costPreviouslyOrdinary .costPreviouslyOrdinary costPreviouslyOrdinary_every_paragraph (.secUS_1252 (fieldOnSale))
  | .secUS_1254 => interpretationOf library costPreviouslyOrdinaryCode costPreviouslyOrdinaryPlan
      .costPreviouslyOrdinary .costPreviouslyOrdinary costPreviouslyOrdinary_every_paragraph (.secUS_1254 (depositsSold))
  | .secUS_1255 => interpretationOf library costPreviouslyOrdinaryCode costPreviouslyOrdinaryPlan
      .costPreviouslyOrdinary .costPreviouslyOrdinary costPreviouslyOrdinary_every_paragraph (.secUS_1255 (fieldOnSale))
  | .secUS_1257 => interpretationOf library costPreviouslyOrdinaryCode costPreviouslyOrdinaryPlan
      .costPreviouslyOrdinary .costPreviouslyOrdinary costPreviouslyOrdinary_every_paragraph (.secUS_1257 (wetAfterChange))
  | .secUS_1401 => interpretationOf library annualEmploymentCode annualEmploymentPlan
      .annualEmployment .annualEmployment annualEmployment_every_paragraph (.secUS_1401 (wagesAndOperation 2025))
  | .secUS_1402 => interpretationOf library annualEmploymentCode annualEmploymentPlan
      .annualEmployment .annualEmployment annualEmployment_every_paragraph (.secUS_1402 (wagesAndOperation 2026))
  | .secUS_2053 => interpretationOf library testamentaryChargesCode testamentaryChargesPlan
      .testamentaryCharges .testamentaryCharges testamentaryCharges_every_paragraph (.secUS_2053 (disallowedClaim))
  | .secUS_2055 => interpretationOf library testamentaryChargesCode testamentaryChargesPlan
      .testamentaryCharges .testamentaryCharges testamentaryCharges_every_paragraph (.secUS_2055 (bequestReformed 84000))
  | .secUS_2058 => interpretationOf library testamentaryChargesCode testamentaryChargesPlan
      .testamentaryCharges .testamentaryCharges testamentaryCharges_every_paragraph (.secUS_2058 (laterStateTax true))
  | .secUS_2522 => interpretationOf library testamentaryChargesCode testamentaryChargesPlan
      .testamentaryCharges .testamentaryCharges testamentaryCharges_every_paragraph (.secUS_2522 (fractionalArtwork))
  | .secUS_2056 => interpretationOf library maritalEventsCode maritalEventsPlan
      .maritalEvents .maritalEvents maritalEvents_every_paragraph (.secUS_2056 (transferInTime true))
  | .secUS_2523 => interpretationOf library maritalEventsCode maritalEventsPlan
      .maritalEvents .maritalEvents maritalEvents_every_paragraph (.secUS_2523 (transferInTime true))
  | .secUS_2056A => interpretationOf library maritalEventsCode maritalEventsPlan
      .maritalEvents .maritalEvents maritalEvents_every_paragraph (.secUS_2056A (survivorCash .principal))
  | .secUS_2501 => interpretationOf library currentGiftsCode currentGiftsPlan
      .currentGifts .currentGifts currentGifts_every_paragraph (.secUS_2501 (foreignDonor .tangible))
  | .secUS_2502 => interpretationOf library currentGiftsCode currentGiftsPlan
      .currentGifts .currentGifts currentGifts_every_paragraph (.secUS_2502 (childGroup 15 .present))
  | .secUS_2503 => interpretationOf library currentGiftsCode currentGiftsPlan
      .currentGifts .currentGifts currentGifts_every_paragraph (.secUS_2503 (childGroup 15 (.minor 20 true false true)))
  | .secUS_2504 => interpretationOf library currentGiftsCode currentGiftsPlan
      .currentGifts .currentGifts currentGifts_every_paragraph (.secUS_2504 (childGroup 15 .present))
  | .secUS_2505 => interpretationOf library currentGiftsCode currentGiftsPlan
      .currentGifts .currentGifts currentGifts_every_paragraph (.secUS_2505 (childGroup 15 .present))
  | .secUS_2511 => interpretationOf library currentGiftsCode currentGiftsPlan
      .currentGifts .currentGifts currentGifts_every_paragraph (.secUS_2511 (formerHolder 5001))
  | .secUS_2512 => interpretationOf library currentGiftsCode currentGiftsPlan
      .currentGifts .currentGifts currentGifts_every_paragraph (.secUS_2512 (foreignDonor .tangible))
  | .secUS_2513 => interpretationOf library currentGiftsCode currentGiftsPlan
      .currentGifts .currentGifts currentGifts_every_paragraph (.secUS_2513 (childGroup 15 .present))
  | .secUS_2101 => interpretationOf library decedentSitusCode decedentSitusPlan
      .decedentSitus .decedentSitus decedentSitus_every_paragraph (.secUS_2101 (overseasShares 2025 true))
  | .secUS_2102 => interpretationOf library decedentSitusCode decedentSitusPlan
      .decedentSitus .decedentSitus decedentSitus_every_paragraph (.secUS_2102 (overseasShares 2025 true))
  | .secUS_2104 => interpretationOf library decedentSitusCode decedentSitusPlan
      .decedentSitus .decedentSitus decedentSitus_every_paragraph (.secUS_2104 (passiveShare 2025))
  | .secUS_2105 => interpretationOf library decedentSitusCode decedentSitusPlan
      .decedentSitus .decedentSitus decedentSitus_every_paragraph (.secUS_2105 (passiveShare 2011))
  | .secUS_2106 => interpretationOf library decedentSitusCode decedentSitusPlan
      .decedentSitus .decedentSitus decedentSitus_every_paragraph (.secUS_2106 (overseasShares 2025 true))
  | .secUS_2107 => interpretationOf library decedentSitusCode decedentSitusPlan
      .decedentSitus .decedentSitus decedentSitus_every_paragraph (.secUS_2107 (expatriatedShares))
  | .secUS_2108 => interpretationOf library decedentSitusCode decedentSitusPlan
      .decedentSitus .decedentSitus decedentSitus_every_paragraph (.secUS_2108 (repealNotice 4))
  | .secUS_2201 => interpretationOf library paidTransfersCode paidTransfersPlan
      .paidTransfers .paidTransfers paidTransfers_every_paragraph (.secUS_2201 (astronautEstate))
  | .secUS_2204 => interpretationOf library paidTransfersCode paidTransfersPlan
      .paidTransfers .paidTransfers paidTransfers_every_paragraph (.secUS_2204 (missingBequest 14))
  | .secUS_2207A => interpretationOf library paidTransfersCode paidTransfersPlan
      .paidTransfers .paidTransfers paidTransfers_every_paragraph (.secUS_2207A (paidByEstate 2044))
  | .secUS_2207B => interpretationOf library paidTransfersCode paidTransfersPlan
      .paidTransfers .paidTransfers paidTransfers_every_paragraph (.secUS_2207B (paidByEstate 2036))

def catalog : List Code := [
  .secUS_216, .secUS_219, .secUS_220, .secUS_221, .secUS_263,
  .secUS_263A, .secUS_277, .secUS_280B, .secUS_280H, .secUS_280F,
  .secUS_265, .secUS_267, .secUS_529, .secUS_529A, .secUS_530,
  .secUS_672, .secUS_673, .secUS_674, .secUS_675, .secUS_676,
  .secUS_677, .secUS_678, .secUS_679, .secUS_641, .secUS_642,
  .secUS_643, .secUS_651, .secUS_652, .secUS_661, .secUS_662,
  .secUS_646, .secUS_664, .secUS_665, .secUS_666, .secUS_667,
  .secUS_668, .secUS_691, .secUS_1001, .secUS_1011, .secUS_1012,
  .secUS_1014, .secUS_1015, .secUS_1016, .secUS_1017, .secUS_1023,
  .secUS_1040, .secUS_1041, .secUS_1033, .secUS_1038, .secUS_1055,
  .secUS_1058, .secUS_1059A, .secUS_1060, .secUS_1063, .secUS_1043,
  .secUS_1061, .secUS_1062, .secUS_1042, .secUS_1059, .secUS_1091,
  .secUS_1092, .secUS_1211, .secUS_1212, .secUS_1221, .secUS_1222,
  .secUS_1223, .secUS_1231, .secUS_1235, .secUS_1236, .secUS_1237,
  .secUS_1239, .secUS_1242, .secUS_1243, .secUS_1244, .secUS_1249,
  .secUS_1253, .secUS_1245, .secUS_1248, .secUS_1250, .secUS_1252,
  .secUS_1254, .secUS_1255, .secUS_1257, .secUS_1401, .secUS_1402,
  .secUS_2053, .secUS_2055, .secUS_2058, .secUS_2522, .secUS_2056,
  .secUS_2523, .secUS_2056A, .secUS_2501, .secUS_2502, .secUS_2503,
  .secUS_2504, .secUS_2505, .secUS_2511, .secUS_2512, .secUS_2513,
  .secUS_2101, .secUS_2102, .secUS_2104, .secUS_2105, .secUS_2106,
  .secUS_2107, .secUS_2108, .secUS_2201, .secUS_2204, .secUS_2207A,
  .secUS_2207B]
end TaxLaw.IncomeDeductionsFamilyContributionsLaw
