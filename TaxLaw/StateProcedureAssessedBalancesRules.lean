import TaxLaw.AuthorityForDeficiencies
import TaxLaw.InterestAndOffsetOfTax
import TaxLaw.StateProcedureAssessedBalancesTexts
namespace TaxLaw.StateProcedureAssessedBalancesLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | assessedBalances (facts : AssessedBalancesQuestion)
  | overpaymentInterestDates (facts : OverpaymentInterestDatesQuestion)
  | intentionallyOverpaid (facts : IntentionallyOverpaidQuestion)
  | exportNoInterest (facts : ExportNoInterestQuestion)
  | fuelClaimInterest (facts : FuelClaimInterestQuestion)
  | railExcessInterest (facts : RailExcessInterestQuestion)
  | periodLiabilityOffsets (facts : PeriodLiabilityOffsetsQuestion)
  | assessmentDiscretion (facts : AssessmentDiscretionQuestion)
  | assessedDeficiencyPenalties (facts : AssessedDeficiencyPenaltiesQuestion)
  | registeredOutOfState (facts : RegisteredOutOfStateQuestion)
  | unreportedMeasures (facts : UnreportedMeasuresQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | assessedBalances (v : Judgments Effect)
  | overpaymentInterestDates (v : Judgments Effect)
  | intentionallyOverpaid (v : Judgments Effect)
  | exportNoInterest (v : Judgments Effect)
  | fuelClaimInterest (v : Judgments Effect)
  | railExcessInterest (v : Judgments Effect)
  | periodLiabilityOffsets (v : Judgments Effect)
  | assessmentDiscretion (v : Judgments Effect)
  | assessedDeficiencyPenalties (v : Judgments Effect)
  | registeredOutOfState (v : Judgments Effect)
  | unreportedMeasures (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .assessedBalances x => ByText.fromRule .assessedBalances
      (ReturnsAndCollectionLaw.resolve (assessedBalancesRule c.label) x) _ (assessedBalances_cases c.label x)
  | .overpaymentInterestDates x => ByText.fromRule .overpaymentInterestDates
      (ReturnsAndCollectionLaw.resolve (overpaymentInterestDatesRule c.label) x) _ (overpaymentInterestDates_cases c.label x)
  | .intentionallyOverpaid x => ByText.fromRule .intentionallyOverpaid
      (ReturnsAndCollectionLaw.resolve (intentionallyOverpaidRule c.label) x) _ (intentionallyOverpaid_cases c.label x)
  | .exportNoInterest x => ByText.fromRule .exportNoInterest
      (ReturnsAndCollectionLaw.resolve (exportNoInterestRule c.label) x) _ (exportNoInterest_cases c.label x)
  | .fuelClaimInterest x => ByText.fromRule .fuelClaimInterest
      (ReturnsAndCollectionLaw.resolve (fuelClaimInterestRule c.label) x) _ (fuelClaimInterest_cases c.label x)
  | .railExcessInterest x => ByText.fromRule .railExcessInterest
      (ReturnsAndCollectionLaw.resolve (railExcessInterestRule c.label) x) _ (railExcessInterest_cases c.label x)
  | .periodLiabilityOffsets x => ByText.fromRule .periodLiabilityOffsets
      (ReturnsAndCollectionLaw.resolve (periodLiabilityOffsetsRule c.label) x) _ (periodLiabilityOffsets_cases c.label x)
  | .assessmentDiscretion x => ByText.fromRule .assessmentDiscretion
      (ReturnsAndCollectionLaw.resolve (assessmentDiscretionRule c.label) x) _ (assessmentDiscretion_cases c.label x)
  | .assessedDeficiencyPenalties x => ByText.fromRule .assessedDeficiencyPenalties
      (ReturnsAndCollectionLaw.resolve (assessedDeficiencyPenaltiesRule c.label) x) _ (assessedDeficiencyPenalties_cases c.label x)
  | .registeredOutOfState x => ByText.fromRule .registeredOutOfState
      (ReturnsAndCollectionLaw.resolve (registeredOutOfStateRule c.label) x) _ (registeredOutOfState_cases c.label x)
  | .unreportedMeasures x => ByText.fromRule .unreportedMeasures
      (ReturnsAndCollectionLaw.resolve (unreportedMeasuresRule c.label) x) _ (unreportedMeasures_cases c.label x)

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
end TaxLaw.StateProcedureAssessedBalancesLaw
