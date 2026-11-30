import TaxLaw.CapitalCostQuestions
import TaxLaw.ContributionTask
import TaxLaw.IncomeDeductionsVoluntaryGiftsTexts
import TaxLaw.TradingQuestions
import TaxLaw.UseAndCostQuestions
namespace TaxLaw.IncomeDeductionsVoluntaryGiftsLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | voluntaryGifts (facts : ContributionTask)
  | industryCharges (facts : UseAndCosts)
  | capitalElections (facts : CapitalElection)
  | tradingBooks (facts : TradingFacts)
  | giftBalance (facts : GiftYear)
  | rentalBalance (facts : RentalOnReturns)
  | buildingYear (facts : EnergyRental)
  | tradingYear (facts : TradingCompany)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | voluntaryGifts (v : Judgments Effect)
  | industryCharges (v : Judgments Effect)
  | capitalElections (v : Judgments Effect)
  | tradingBooks (v : Judgments Effect)
  | giftBalance (v : FundBalances)
  | rentalBalance (v : RentalBalance)
  | buildingYear (v : EnergyReturn)
  | tradingYear (v : TradingResult)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .voluntaryGifts x => ByText.fromRule .voluntaryGifts
      (ReturnsAndCollectionLaw.resolve (voluntaryGiftsRule c.label) x) _ (voluntaryGifts_cases c.label x)
  | .industryCharges x => ByText.fromRule .industryCharges
      (ReturnsAndCollectionLaw.resolve (industryChargesRule c.label) x) _ (industryCharges_cases c.label x)
  | .capitalElections x => ByText.fromRule .capitalElections
      (ReturnsAndCollectionLaw.resolve (capitalElectionsRule c.label) x) _ (capitalElections_cases c.label x)
  | .tradingBooks x => ByText.fromRule .tradingBooks
      (ReturnsAndCollectionLaw.resolve (tradingBooksRule c.label) x) _ (tradingBooks_cases c.label x)
  | .giftBalance x => ByText.fromRule .giftBalance
      (ReturnsAndCollectionLaw.resolve (giftBalanceRule c.label) x) _ (giftBalance_cases c.label x)
  | .rentalBalance x => ByText.fromRule .rentalBalance
      (ReturnsAndCollectionLaw.resolve (rentalBalanceRule c.label) x) _ (rentalBalance_cases c.label x)
  | .buildingYear x => ByText.fromRule .buildingYear
      (ReturnsAndCollectionLaw.resolve (buildingYearRule c.label) x) _ (buildingYear_cases c.label x)
  | .tradingYear x => ByText.fromRule .tradingYear
      (ReturnsAndCollectionLaw.resolve (tradingYearRule c.label) x) _ (tradingYear_cases c.label x)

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
end TaxLaw.IncomeDeductionsVoluntaryGiftsLaw
