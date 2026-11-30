import TaxLaw.ExciseFilingSources
import TaxLaw.FranchiseRightsSources
import TaxLaw.StateProcedureConferenceRightsTexts
import TaxLaw.TaxpayerRightsSources
namespace TaxLaw.StateProcedureConferenceRightsLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | conferenceRights (facts : ConferenceRightsQuestion)
  | payerCommunications (facts : PayerCommunicationsQuestion)
  | taxEducation (facts : TaxEducationQuestion)
  | franchiseRightsAct (facts : FranchiseRightsActQuestion)
  | franchiseAdvocate (facts : FranchiseAdvocateQuestion)
  | franchiseCollectionRights (facts : FranchiseCollectionRightsQuestion)
  | agencyDiscipline (facts : AgencyDisciplineQuestion)
  | excisePartnership (facts : ExcisePartnershipQuestion)
  | exciseLevyAdjustment (facts : ExciseLevyAdjustmentQuestion)
  | installmentStatement (facts : InstallmentStatementQuestion)
  | costOfCollection (facts : CostOfCollectionQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | conferenceRights (v : Judgments Effect)
  | payerCommunications (v : Judgments Effect)
  | taxEducation (v : Judgments Effect)
  | franchiseRightsAct (v : Judgments Effect)
  | franchiseAdvocate (v : Judgments Effect)
  | franchiseCollectionRights (v : Judgments Effect)
  | agencyDiscipline (v : Judgments Effect)
  | excisePartnership (v : Judgments Effect)
  | exciseLevyAdjustment (v : Judgments Effect)
  | installmentStatement (v : Judgments Effect)
  | costOfCollection (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .conferenceRights x => ByText.fromRule .conferenceRights
      (ReturnsAndCollectionLaw.resolve (conferenceRightsRule c.label) x) _ (conferenceRights_cases c.label x)
  | .payerCommunications x => ByText.fromRule .payerCommunications
      (ReturnsAndCollectionLaw.resolve (payerCommunicationsRule c.label) x) _ (payerCommunications_cases c.label x)
  | .taxEducation x => ByText.fromRule .taxEducation
      (ReturnsAndCollectionLaw.resolve (taxEducationRule c.label) x) _ (taxEducation_cases c.label x)
  | .franchiseRightsAct x => ByText.fromRule .franchiseRightsAct
      (ReturnsAndCollectionLaw.resolve (franchiseRightsActRule c.label) x) _ (franchiseRightsAct_cases c.label x)
  | .franchiseAdvocate x => ByText.fromRule .franchiseAdvocate
      (ReturnsAndCollectionLaw.resolve (franchiseAdvocateRule c.label) x) _ (franchiseAdvocate_cases c.label x)
  | .franchiseCollectionRights x => ByText.fromRule .franchiseCollectionRights
      (ReturnsAndCollectionLaw.resolve (franchiseCollectionRightsRule c.label) x) _ (franchiseCollectionRights_cases c.label x)
  | .agencyDiscipline x => ByText.fromRule .agencyDiscipline
      (ReturnsAndCollectionLaw.resolve (agencyDisciplineRule c.label) x) _ (agencyDiscipline_cases c.label x)
  | .excisePartnership x => ByText.fromRule .excisePartnership
      (ReturnsAndCollectionLaw.resolve (excisePartnershipRule c.label) x) _ (excisePartnership_cases c.label x)
  | .exciseLevyAdjustment x => ByText.fromRule .exciseLevyAdjustment
      (ReturnsAndCollectionLaw.resolve (exciseLevyAdjustmentRule c.label) x) _ (exciseLevyAdjustment_cases c.label x)
  | .installmentStatement x => ByText.fromRule .installmentStatement
      (ReturnsAndCollectionLaw.resolve (installmentStatementRule c.label) x) _ (installmentStatement_cases c.label x)
  | .costOfCollection x => ByText.fromRule .costOfCollection
      (ReturnsAndCollectionLaw.resolve (costOfCollectionRule c.label) x) _ (costOfCollection_cases c.label x)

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
end TaxLaw.StateProcedureConferenceRightsLaw
