import TaxLaw.CaliforniaDeductionChanges
import TaxLaw.ExchangeTaxRule
import TaxLaw.IncomeDeductionsTexts
import TaxLaw.ProfitPresumption
import TaxLaw.StockDispositionRules
import TaxLaw.WithholdingPeriods
namespace TaxLaw.IncomeDeductionsLaw
open Lean
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | expenseEligibility (facts : ExpenseQuestion)
  | activityProfit (facts : ProfitQuestion)
  | movingExpenses (facts : MovingQuery)
  | accountTests (facts : HealthQuery)
  | deductionDifferences (facts : StateIssue)
  | premiumEligibility (facts : ExchangeQuery)
  | installmentPenalty (facts : EstimateQuestion)
  | statusAndRates (facts : AssessmentIssue)
  | taxableRates (facts : IncomeTaxQuestion)
  | stockChain (facts : StockReviewTask)
  | transfersTax (facts : ExchangeWages)
  | newStockTax (facts : ReplacementPool)
  | derivedFiling (facts : UnmarriedReturn)
  | postedPenalty (facts : SourceAndPeriods)
  | penaltyBoth (facts : PaymentMethod)
  | expenseTax (facts : ExpenseReturn)
  | movingTax (facts : MovingHome)
  | accountTax (facts : AccountHolder)
  | premiumTax (facts : ExchangeReturn)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | expenseEligibility (v : Judgments Effect)
  | activityProfit (v : Judgments Effect)
  | movingExpenses (v : Judgments Effect)
  | accountTests (v : Judgments Effect)
  | deductionDifferences (v : Judgments Effect)
  | premiumEligibility (v : Judgments Effect)
  | installmentPenalty (v : Judgments Effect)
  | statusAndRates (v : Judgments Effect)
  | taxableRates (v : Judgments Effect)
  | stockChain (v : Judgments Effect)
  | transfersTax (v : HolderComparison)
  | newStockTax (v : ReplacementComparison)
  | derivedFiling (v : IncomeComparison)
  | postedPenalty (v : PostedPenalty)
  | penaltyBoth (v : PenaltiesBoth)
  | expenseTax (v : ExpenseBill)
  | movingTax (v : MovingBill)
  | accountTax (v : HealthBill)
  | premiumTax (v : PremiumBill)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .expenseEligibility x => ByText.fromRule .expenseEligibility
      (ReturnsAndCollectionLaw.resolve (expenseEligibilityRule c.label) x) _ (expenseEligibility_cases c.label x)
  | .activityProfit x => ByText.fromRule .activityProfit
      (ReturnsAndCollectionLaw.resolve (activityProfitRule c.label) x) _ (activityProfit_cases c.label x)
  | .movingExpenses x => ByText.fromRule .movingExpenses
      (ReturnsAndCollectionLaw.resolve (movingExpensesRule c.label) x) _ (movingExpenses_cases c.label x)
  | .accountTests x => ByText.fromRule .accountTests
      (ReturnsAndCollectionLaw.resolve (accountTestsRule c.label) x) _ (accountTests_cases c.label x)
  | .deductionDifferences x => ByText.fromRule .deductionDifferences
      (ReturnsAndCollectionLaw.resolve (deductionDifferencesRule c.label) x) _ (deductionDifferences_cases c.label x)
  | .premiumEligibility x => ByText.fromRule .premiumEligibility
      (ReturnsAndCollectionLaw.resolve (premiumEligibilityRule c.label) x) _ (premiumEligibility_cases c.label x)
  | .installmentPenalty x => ByText.fromRule .installmentPenalty
      (ReturnsAndCollectionLaw.resolve (installmentPenaltyRule c.label) x) _ (installmentPenalty_cases c.label x)
  | .statusAndRates x => ByText.fromRule .statusAndRates
      (ReturnsAndCollectionLaw.resolve (statusAndRatesRule c.label) x) _ (statusAndRates_cases c.label x)
  | .taxableRates x => ByText.fromRule .taxableRates
      (ReturnsAndCollectionLaw.resolve (taxableRatesRule c.label) x) _ (taxableRates_cases c.label x)
  | .stockChain x => ByText.fromRule .stockChain
      (ReturnsAndCollectionLaw.resolve (stockChainRule c.label) x) _ (stockChain_cases c.label x)
  | .transfersTax x => ByText.fromRule .transfersTax
      (ReturnsAndCollectionLaw.resolve (transfersTaxRule c.label) x) _ (transfersTax_cases c.label x)
  | .newStockTax x => ByText.fromRule .newStockTax
      (ReturnsAndCollectionLaw.resolve (newStockTaxRule c.label) x) _ (newStockTax_cases c.label x)
  | .derivedFiling x => ByText.fromRule .derivedFiling
      (ReturnsAndCollectionLaw.resolve (derivedFilingRule c.label) x) _ (derivedFiling_cases c.label x)
  | .postedPenalty x => ByText.fromRule .postedPenalty
      (ReturnsAndCollectionLaw.resolve (postedPenaltyRule c.label) x) _ (postedPenalty_cases c.label x)
  | .penaltyBoth x => ByText.fromRule .penaltyBoth
      (ReturnsAndCollectionLaw.resolve (penaltyBothRule c.label) x) _ (penaltyBoth_cases c.label x)
  | .expenseTax x => ByText.fromRule .expenseTax
      (ReturnsAndCollectionLaw.resolve (expenseTaxRule c.label) x) _ (expenseTax_cases c.label x)
  | .movingTax x => ByText.fromRule .movingTax
      (ReturnsAndCollectionLaw.resolve (movingTaxRule c.label) x) _ (movingTax_cases c.label x)
  | .accountTax x => ByText.fromRule .accountTax
      (ReturnsAndCollectionLaw.resolve (accountTaxRule c.label) x) _ (accountTax_cases c.label x)
  | .premiumTax x => ByText.fromRule .premiumTax
      (ReturnsAndCollectionLaw.resolve (premiumTaxRule c.label) x) _ (premiumTax_cases c.label x)

def library : ByText.Group Code Question Reply := ⟨Code.words,findRule⟩
abbrev Given := ByText.Input Code Question
abbrev Enrolled := library.Entry
abbrev program := library.program
abbrev consequence := library.apply
abbrev Disposition := SourceReading.Decision Reply

theorem on_text {p : Paragraphs.Page} (c : Enrolled p) (g : Option Bool) (q : Question) (v : Reply) :
    consequence ⟨c.rule,g,q⟩ = .effect v ↔
      g = some true ∧ p.body.map Prod.snd = c.rule.words ∧ (findRule c.rule q).permits v :=
  ByText.full_reading library c g q v
end TaxLaw.IncomeDeductionsLaw
