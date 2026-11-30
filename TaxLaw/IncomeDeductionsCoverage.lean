import TaxLaw.IncomeDeductionsRules
namespace TaxLaw.IncomeDeductionsLaw
open Lean
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def expenseEligibilityCode : ExpenseQuestion → Code
  | .generalItems .. => .generalItems
  | .individualItems .. => .individualItems
  | .nonbusinessCosts .. => .nonbusinessCosts
  | .companyItems .. => .companyItems
  | .nondeductible .. => .nondeductible
  | .privateUse .. => .privateUse
  | .standingCrop .. => .standingCrop
  | .coalOrIron .. => .coalOrIron
  | .wastingInterest .. => .wastingInterest

theorem expenseEligibility_every_paragraph (x : ExpenseQuestion) :
    coveredRows (expensePlan x) (expenseEligibilityCode x).words ∧
    consequence ⟨expenseEligibilityCode x,some true,.expenseEligibility x⟩ = .effect (.expenseEligibility (decidePlan (expensePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def activityProfitCode : ProfitQuestion → Code
  | .profitActivity .. => .profitActivity

theorem activityProfit_every_paragraph (x : ProfitQuestion) :
    coveredRows (profitPlan x) (activityProfitCode x).words ∧
    consequence ⟨activityProfitCode x,some true,.activityProfit x⟩ = .effect (.activityProfit (decidePlan (profitPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def movingExpensesCode : MovingQuery → Code
  | .workMove .. => .workMove

theorem movingExpenses_every_paragraph (x : MovingQuery) :
    coveredRows (movingPlan x) (movingExpensesCode x).words ∧
    consequence ⟨movingExpensesCode x,some true,.movingExpenses x⟩ = .effect (.movingExpenses (decidePlan (movingPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def accountTestsCode : HealthQuery → Code
  | .healthSavings .. => .healthSavings

theorem accountTests_every_paragraph (x : HealthQuery) :
    coveredRows (hsaPlan x) (accountTestsCode x).words ∧
    consequence ⟨accountTestsCode x,some true,.accountTests x⟩ = .effect (.accountTests (decidePlan (hsaPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def deductionDifferencesCode : StateIssue → Code
  | .floor17076 .. => .floor17076
  | .adoptDeductions .. => .adoptDeductions
  | .olderFederalLaw .. => .olderFederalLaw
  | .disapplyHSA .. => .disapplyHSA

theorem deductionDifferences_every_paragraph (x : StateIssue) :
    coveredRows (deductionChanges x) (deductionDifferencesCode x).words ∧
    consequence ⟨deductionDifferencesCode x,some true,.deductionDifferences x⟩ = .effect (.deductionDifferences (decidePlan (deductionChanges x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def premiumEligibilityCode : ExchangeQuery → Code
  | .premiumAssistance .. => .premiumAssistance

theorem premiumEligibility_every_paragraph (x : ExchangeQuery) :
    coveredRows (exchangePlan x) (premiumEligibilityCode x).words ∧
    consequence ⟨premiumEligibilityCode x,some true,.premiumEligibility x⟩ = .effect (.premiumEligibility (decidePlan (exchangePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def installmentPenaltyCode : EstimateQuestion → Code
  | .federalPeriods .. => .federalPeriods
  | .californiaPeriods .. => .californiaPeriods
  | .californiaPercentages .. => .californiaPercentages
  | .prior1998 .. => .prior1998
  | .millionBarrier .. => .millionBarrier
  | .otherStateChange .. => .otherStateChange
  | .ftbError .. => .ftbError
  | .actOf2005 .. => .actOf2005
  | .actOf2007 .. => .actOf2007

theorem installmentPenalty_every_paragraph (x : EstimateQuestion) :
    coveredRows (estimatePlan x) (installmentPenaltyCode x).words ∧
    consequence ⟨installmentPenaltyCode x,some true,.installmentPenalty x⟩ = .effect (.installmentPenalty (decidePlan (estimatePlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def statusAndRatesCode : AssessmentIssue → Code
  | .two .. => .two
  | .separatePartner .. => .separatePartner
  | .table3 .. => .table3
  | .table17048 .. => .table17048
  | .californiaHead .. => .californiaHead
  | .californiaSurvivor .. => .californiaSurvivor
  | .californiaRates .. => .californiaRates
  | .levyIncome .. => .levyIncome
  | .halfMarried .. => .halfMarried
  | .millionSurtax .. => .millionSurtax
  | .taxedInvestments .. => .taxedInvestments

theorem statusAndRates_every_paragraph (x : AssessmentIssue) :
    coveredRows (statusAndRatesPlan x) (statusAndRatesCode x).words ∧
    consequence ⟨statusAndRatesCode x,some true,.statusAndRates x⟩ = .effect (.statusAndRates (decidePlan (statusAndRatesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def taxableRatesCode : IncomeTaxQuestion → Code
  | .rateOne .. => .rateOne

theorem taxableRates_every_paragraph (x : IncomeTaxQuestion) :
    coveredRows (taxableRatesPlan x) (taxableRatesCode x).words ∧
    consequence ⟨taxableRatesCode x,some true,.taxableRates x⟩ = .effect (.taxableRates (decidePlan (taxableRatesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def stockChainCode : StockReviewTask → Code
  | .shares1202 .. => .shares1202
  | .state18152 .. => .state18152
  | .repurchase1045 .. => .repurchase1045
  | .state18038 .. => .state18038

theorem stockChain_every_paragraph (x : StockReviewTask) :
    coveredRows (stockExclusionPlan x) (stockChainCode x).words ∧
    consequence ⟨stockChainCode x,some true,.stockChain x⟩ = .effect (.stockChain (decidePlan (stockExclusionPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .generalItems => interpretationOf library expenseEligibilityCode expensePlan
      .expenseEligibility .expenseEligibility expenseEligibility_every_paragraph (.generalItems ⟨true,false,false,false,300⟩)
  | .individualItems => interpretationOf library expenseEligibilityCode expensePlan
      .expenseEligibility .expenseEligibility expenseEligibility_every_paragraph (.individualItems ⟨false,true,false,false,4500⟩)
  | .nonbusinessCosts => interpretationOf library expenseEligibilityCode expensePlan
      .expenseEligibility .expenseEligibility expenseEligibility_every_paragraph (.nonbusinessCosts (preparationCosts 4500))
  | .companyItems => interpretationOf library expenseEligibilityCode expensePlan
      .expenseEligibility .expenseEligibility expenseEligibility_every_paragraph (.companyItems ⟨false,false,true,false,4800⟩)
  | .nondeductible => interpretationOf library expenseEligibilityCode expensePlan
      .expenseEligibility .expenseEligibility expenseEligibility_every_paragraph (.nondeductible ⟨false,true,false,true,1200⟩)
  | .privateUse => interpretationOf library expenseEligibilityCode expensePlan
      .expenseEligibility .expenseEligibility expenseEligibility_every_paragraph (.privateUse true ⟨false,true,true,false⟩)
  | .standingCrop => interpretationOf library expenseEligibilityCode expensePlan
      .expenseEligibility .expenseEligibility expenseEligibility_every_paragraph (.standingCrop true true true)
  | .coalOrIron => interpretationOf library expenseEligibilityCode expensePlan
      .expenseEligibility .expenseEligibility expenseEligibility_every_paragraph (.coalOrIron ⟨true,true,5000,200,800,4000,500⟩)
  | .wastingInterest => interpretationOf library expenseEligibilityCode expensePlan
      .expenseEligibility .expenseEligibility expenseEligibility_every_paragraph (.wastingInterest true true true true)
  | .profitActivity => interpretationOf library activityProfitCode profitPlan
      .activityProfit .activityProfit activityProfit_every_paragraph (.profitActivity (hobby false))
  | .workMove => interpretationOf library movingExpensesCode movingPlan
      .movingExpenses .movingExpenses movingExpenses_every_paragraph (.workMove true (officeRelocation 53))
  | .healthSavings => interpretationOf library accountTestsCode hsaPlan
      .accountTests .accountTests accountTests_every_paragraph (.healthSavings decemberHsa)
  | .floor17076 => interpretationOf library deductionDifferencesCode deductionChanges
      .deductionDifferences .deductionDifferences deductionDifferences_every_paragraph (.floor17076 100000 1500 3001 true)
  | .adoptDeductions => interpretationOf library deductionDifferencesCode deductionChanges
      .deductionDifferences .deductionDifferences deductionDifferences_every_paragraph (.adoptDeductions 7 false)
  | .olderFederalLaw => interpretationOf library deductionDifferencesCode deductionChanges
      .deductionDifferences .deductionDifferences deductionDifferences_every_paragraph (.olderFederalLaw "217" (officeRelocation 53))
  | .disapplyHSA => interpretationOf library deductionDifferencesCode deductionChanges
      .deductionDifferences .deductionDifferences deductionDifferences_every_paragraph (.disapplyHSA (accountExample false))
  | .premiumAssistance => interpretationOf library premiumEligibilityCode exchangePlan
      .premiumEligibility .premiumEligibility premiumEligibility_every_paragraph (.premiumAssistance exchangeReview)
  | .federalPeriods => interpretationOf library installmentPenaltyCode estimatePlan
      .installmentPenalty .installmentPenalty installmentPenalty_every_paragraph (.federalPeriods sampleYear)
  | .californiaPeriods => interpretationOf library installmentPenaltyCode estimatePlan
      .installmentPenalty .installmentPenalty installmentPenalty_every_paragraph (.californiaPeriods (stateExample 1000000))
  | .californiaPercentages => interpretationOf library installmentPenaltyCode estimatePlan
      .installmentPenalty .installmentPenalty installmentPenalty_every_paragraph (.californiaPercentages 2025 18000 ⟨100,12000,14500,18000⟩)
  | .prior1998 => interpretationOf library installmentPenaltyCode estimatePlan
      .installmentPenalty .installmentPenalty installmentPenalty_every_paragraph (.prior1998 ⟨1998,1,1⟩ true 11000)
  | .millionBarrier => interpretationOf library installmentPenaltyCode estimatePlan
      .installmentPenalty .installmentPenalty installmentPenalty_every_paragraph (.millionBarrier (stateExample 1000000))
  | .otherStateChange => interpretationOf library installmentPenaltyCode estimatePlan
      .installmentPenalty .installmentPenalty installmentPenalty_every_paragraph (.otherStateChange (causedUsing 2025) true true)
  | .ftbError => interpretationOf library installmentPenaltyCode estimatePlan
      .installmentPenalty .installmentPenalty installmentPenalty_every_paragraph (.ftbError (causedUsing 2025) true true)
  | .actOf2005 => interpretationOf library installmentPenaltyCode estimatePlan
      .installmentPenalty .installmentPenalty installmentPenalty_every_paragraph (.actOf2005 (causedUsing 2005) true)
  | .actOf2007 => interpretationOf library installmentPenaltyCode estimatePlan
      .installmentPenalty .installmentPenalty installmentPenalty_every_paragraph (.actOf2007 (causedUsing 2007) true)
  | .two => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.two (recentlyWidowed 6001))
  | .separatePartner => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.separatePartner (separatedParent 183))
  | .table3 => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.table3 atTableEnd)
  | .table17048 => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.table17048 atTableEnd)
  | .californiaHead => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.californiaHead (separatedParent 183) false)
  | .californiaSurvivor => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.californiaSurvivor (recentlyWidowed 6000))
  | .californiaRates => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.californiaRates statePartYear)
  | .levyIncome => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.levyIncome ⟨.municipalCorporation,true,true,true,true⟩)
  | .halfMarried => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.halfMarried ⟨.qss,150002⟩)
  | .millionSurtax => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.millionSurtax ⟨20250101,1250000,[.credits17039,.joint17045],true⟩)
  | .taxedInvestments => interpretationOf library statusAndRatesCode statusAndRatesPlan
      .statusAndRates .statusAndRates statusAndRates_every_paragraph (.taxedInvestments investmentYear)
  | .rateOne => interpretationOf library taxableRatesCode taxableRatesPlan
      .taxableRates .taxableRates taxableRates_every_paragraph (.rateOne ordinaryStockSale)
  | .shares1202 => interpretationOf library stockChainCode stockExclusionPlan
      .stockChain .stockChain stockChain_every_paragraph (.shares1202 (mergerSale false).facts)
  | .state18152 => interpretationOf library stockChainCode stockExclusionPlan
      .stockChain .stockChain stockChain_every_paragraph (.state18152 (mergerSale true).facts)
  | .repurchase1045 => interpretationOf library stockChainCode stockExclusionPlan
      .stockChain .stockChain stockChain_every_paragraph (.repurchase1045 (TaxLaw.StockExclusionLaw.twoNew 0))
  | .state18038 => interpretationOf library stockChainCode stockExclusionPlan
      .stockChain .stockChain stockChain_every_paragraph (.state18038 (TaxLaw.StockExclusionLaw.twoNew 12000))

def catalog : List Code := [
  .generalItems, .individualItems, .nonbusinessCosts, .companyItems, .nondeductible,
  .privateUse, .standingCrop, .coalOrIron, .wastingInterest, .profitActivity,
  .workMove, .healthSavings, .floor17076, .adoptDeductions, .olderFederalLaw,
  .disapplyHSA, .premiumAssistance, .federalPeriods, .californiaPeriods, .californiaPercentages,
  .prior1998, .millionBarrier, .otherStateChange, .ftbError, .actOf2005,
  .actOf2007, .two, .separatePartner, .table3, .table17048,
  .californiaHead, .californiaSurvivor, .californiaRates, .levyIncome, .halfMarried,
  .millionSurtax, .taxedInvestments, .rateOne, .shares1202, .state18152,
  .repurchase1045, .state18038]
end TaxLaw.IncomeDeductionsLaw
