import TaxLaw.CollectingAndSecuringBills
import TaxLaw.DeterminingAnnualLocalRates
import TaxLaw.LiensOnSeparateAssessments
import TaxLaw.LocalEqualizationAppeals
import TaxLaw.ParcelRefundAndSpecialCharges
import TaxLaw.StateProcedureJudicialParcelRefundsTexts
namespace TaxLaw.StateProcedureJudicialParcelRefundsLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | judicialParcelRefunds (facts : JudicialParcelRefundsQuestion)
  | animalsAndAirframes (facts : AnimalsAndAirframesQuestion)
  | countyBillChannels (facts : CountyBillChannelsQuestion)
  | countyBillPreparation (facts : CountyBillPreparationQuestion)
  | unsecuredBillEnforcement (facts : UnsecuredBillEnforcementQuestion)
  | cumulativeParcelRolls (facts : CumulativeParcelRollsQuestion)
  | relatedLandLiens (facts : RelatedLandLiensQuestion)
  | localFinanceBasis (facts : LocalFinanceBasisQuestion)
  | localCeilings (facts : LocalCeilingsQuestion)
  | localMandateVotes (facts : LocalMandateVotesQuestion)
  | countyDocket (facts : CountyDocketQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | judicialParcelRefunds (v : Judgments RegionalEffect)
  | animalsAndAirframes (v : Judgments RegionalEffect)
  | countyBillChannels (v : Judgments RegionalEffect)
  | countyBillPreparation (v : Judgments RegionalEffect)
  | unsecuredBillEnforcement (v : Judgments RegionalEffect)
  | cumulativeParcelRolls (v : Judgments RegionalEffect)
  | relatedLandLiens (v : Judgments RegionalEffect)
  | localFinanceBasis (v : Judgments RegionalEffect)
  | localCeilings (v : Judgments RegionalEffect)
  | localMandateVotes (v : Judgments RegionalEffect)
  | countyDocket (v : Judgments RegionalEffect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .judicialParcelRefunds x => ByText.fromRule .judicialParcelRefunds
      (ReturnsAndCollectionLaw.resolve (judicialParcelRefundsRule c.label) x) _ (judicialParcelRefunds_cases c.label x)
  | .animalsAndAirframes x => ByText.fromRule .animalsAndAirframes
      (ReturnsAndCollectionLaw.resolve (animalsAndAirframesRule c.label) x) _ (animalsAndAirframes_cases c.label x)
  | .countyBillChannels x => ByText.fromRule .countyBillChannels
      (ReturnsAndCollectionLaw.resolve (countyBillChannelsRule c.label) x) _ (countyBillChannels_cases c.label x)
  | .countyBillPreparation x => ByText.fromRule .countyBillPreparation
      (ReturnsAndCollectionLaw.resolve (countyBillPreparationRule c.label) x) _ (countyBillPreparation_cases c.label x)
  | .unsecuredBillEnforcement x => ByText.fromRule .unsecuredBillEnforcement
      (ReturnsAndCollectionLaw.resolve (unsecuredBillEnforcementRule c.label) x) _ (unsecuredBillEnforcement_cases c.label x)
  | .cumulativeParcelRolls x => ByText.fromRule .cumulativeParcelRolls
      (ReturnsAndCollectionLaw.resolve (cumulativeParcelRollsRule c.label) x) _ (cumulativeParcelRolls_cases c.label x)
  | .relatedLandLiens x => ByText.fromRule .relatedLandLiens
      (ReturnsAndCollectionLaw.resolve (relatedLandLiensRule c.label) x) _ (relatedLandLiens_cases c.label x)
  | .localFinanceBasis x => ByText.fromRule .localFinanceBasis
      (ReturnsAndCollectionLaw.resolve (localFinanceBasisRule c.label) x) _ (localFinanceBasis_cases c.label x)
  | .localCeilings x => ByText.fromRule .localCeilings
      (ReturnsAndCollectionLaw.resolve (localCeilingsRule c.label) x) _ (localCeilings_cases c.label x)
  | .localMandateVotes x => ByText.fromRule .localMandateVotes
      (ReturnsAndCollectionLaw.resolve (localMandateVotesRule c.label) x) _ (localMandateVotes_cases c.label x)
  | .countyDocket x => ByText.fromRule .countyDocket
      (ReturnsAndCollectionLaw.resolve (countyDocketRule c.label) x) _ (countyDocket_cases c.label x)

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
end TaxLaw.StateProcedureJudicialParcelRefundsLaw
