import TaxLaw.CaliforniaInterestAbatement
import TaxLaw.DistrictPublicPurposeTaxes
import TaxLaw.IncomeAwardRules
import TaxLaw.RecoveryOfIncomeTaxPayments
import TaxLaw.ReviewOfIncomeDeficiencies
import TaxLaw.SpecialLocalRatePowers
import TaxLaw.StateProcedureIncomeCreditInterestTexts
import TaxLaw.TransactionsTaxPowers
namespace TaxLaw.StateProcedureIncomeCreditInterestLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | incomeCreditInterest (facts : IncomeCreditInterestQuestion)
  | mistakenIncomePayments (facts : MistakenIncomePaymentsQuestion)
  | incomeAssessmentNotice (facts : IncomeAssessmentNoticeQuestion)
  | contestingIncomeDeficiencies (facts : ContestingIncomeDeficienciesQuestion)
  | interestErrorAndDelay (facts : InterestErrorAndDelayQuestion)
  | districtTaxPower (facts : DistrictTaxPowerQuestion)
  | districtOperationAndChallenge (facts : DistrictOperationAndChallengeQuestion)
  | districtSpecificCeilings (facts : DistrictSpecificCeilingsQuestion)
  | dedicatedCityLevies (facts : DedicatedCityLeviesQuestion)
  | localCommunityPurposes (facts : LocalCommunityPurposesQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | incomeCreditInterest (v : Judgments Effect)
  | mistakenIncomePayments (v : Judgments Effect)
  | incomeAssessmentNotice (v : Judgments Effect)
  | contestingIncomeDeficiencies (v : Judgments Effect)
  | interestErrorAndDelay (v : Judgments Effect)
  | districtTaxPower (v : Judgments Effect)
  | districtOperationAndChallenge (v : Judgments Effect)
  | districtSpecificCeilings (v : Judgments Effect)
  | dedicatedCityLevies (v : Judgments Effect)
  | localCommunityPurposes (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .incomeCreditInterest x => ByText.fromRule .incomeCreditInterest
      (ReturnsAndCollectionLaw.resolve (incomeCreditInterestRule c.label) x) _ (incomeCreditInterest_cases c.label x)
  | .mistakenIncomePayments x => ByText.fromRule .mistakenIncomePayments
      (ReturnsAndCollectionLaw.resolve (mistakenIncomePaymentsRule c.label) x) _ (mistakenIncomePayments_cases c.label x)
  | .incomeAssessmentNotice x => ByText.fromRule .incomeAssessmentNotice
      (ReturnsAndCollectionLaw.resolve (incomeAssessmentNoticeRule c.label) x) _ (incomeAssessmentNotice_cases c.label x)
  | .contestingIncomeDeficiencies x => ByText.fromRule .contestingIncomeDeficiencies
      (ReturnsAndCollectionLaw.resolve (contestingIncomeDeficienciesRule c.label) x) _ (contestingIncomeDeficiencies_cases c.label x)
  | .interestErrorAndDelay x => ByText.fromRule .interestErrorAndDelay
      (ReturnsAndCollectionLaw.resolve (interestErrorAndDelayRule c.label) x) _ (interestErrorAndDelay_cases c.label x)
  | .districtTaxPower x => ByText.fromRule .districtTaxPower
      (ReturnsAndCollectionLaw.resolve (districtTaxPowerRule c.label) x) _ (districtTaxPower_cases c.label x)
  | .districtOperationAndChallenge x => ByText.fromRule .districtOperationAndChallenge
      (ReturnsAndCollectionLaw.resolve (districtOperationAndChallengeRule c.label) x) _ (districtOperationAndChallenge_cases c.label x)
  | .districtSpecificCeilings x => ByText.fromRule .districtSpecificCeilings
      (ReturnsAndCollectionLaw.resolve (districtSpecificCeilingsRule c.label) x) _ (districtSpecificCeilings_cases c.label x)
  | .dedicatedCityLevies x => ByText.fromRule .dedicatedCityLevies
      (ReturnsAndCollectionLaw.resolve (dedicatedCityLeviesRule c.label) x) _ (dedicatedCityLevies_cases c.label x)
  | .localCommunityPurposes x => ByText.fromRule .localCommunityPurposes
      (ReturnsAndCollectionLaw.resolve (localCommunityPurposesRule c.label) x) _ (localCommunityPurposes_cases c.label x)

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
end TaxLaw.StateProcedureIncomeCreditInterestLaw
