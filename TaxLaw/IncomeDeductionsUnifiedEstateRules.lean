import TaxLaw.DeferredHousingQueries
import TaxLaw.EstateOffsetQuestions
import TaxLaw.HomeAidQueries
import TaxLaw.IncomeDeductionsUnifiedEstateTexts
import TaxLaw.TransferAssessmentQueries
namespace TaxLaw.IncomeDeductionsUnifiedEstateLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | unifiedEstate (facts : EstateMeasure)
  | deathCredits (facts : DeathCredits)
  | homeOwnerAid (facts : DwellingAidTest)
  | ownerDeferral (facts : DeferralFiling)
  | successive (facts : DeathPair)
  | pq (facts : SchedulePQ)
  | householdAid (facts : HomeAid)
  | deferAndRepay (facts : PostponeAndRepay)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | unifiedEstate (v : Judgments Effect)
  | deathCredits (v : Judgments Effect)
  | homeOwnerAid (v : Judgments Effect)
  | ownerDeferral (v : Judgments Effect)
  | successive (v : DeathTaxPair)
  | pq (v : SchedulePQResult)
  | householdAid (v : HomeAidResult)
  | deferAndRepay (v : HomeObligation)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .unifiedEstate x => ByText.fromRule .unifiedEstate
      (ReturnsAndCollectionLaw.resolve (unifiedEstateRule c.label) x) _ (unifiedEstate_cases c.label x)
  | .deathCredits x => ByText.fromRule .deathCredits
      (ReturnsAndCollectionLaw.resolve (deathCreditsRule c.label) x) _ (deathCredits_cases c.label x)
  | .homeOwnerAid x => ByText.fromRule .homeOwnerAid
      (ReturnsAndCollectionLaw.resolve (homeOwnerAidRule c.label) x) _ (homeOwnerAid_cases c.label x)
  | .ownerDeferral x => ByText.fromRule .ownerDeferral
      (ReturnsAndCollectionLaw.resolve (ownerDeferralRule c.label) x) _ (ownerDeferral_cases c.label x)
  | .successive x => ByText.fromRule .successive
      (ReturnsAndCollectionLaw.resolve (successiveRule c.label) x) _ (successive_cases c.label x)
  | .pq x => ByText.fromRule .pq
      (ReturnsAndCollectionLaw.resolve (pqRule c.label) x) _ (pq_cases c.label x)
  | .householdAid x => ByText.fromRule .householdAid
      (ReturnsAndCollectionLaw.resolve (householdAidRule c.label) x) _ (householdAid_cases c.label x)
  | .deferAndRepay x => ByText.fromRule .deferAndRepay
      (ReturnsAndCollectionLaw.resolve (deferAndRepayRule c.label) x) _ (deferAndRepay_cases c.label x)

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
end TaxLaw.IncomeDeductionsUnifiedEstateLaw
