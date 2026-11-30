import TaxLaw.EnforceablePropertyValuations
import TaxLaw.ReportingAndCorrectingTheRoll
import TaxLaw.StateProcedureCompletingLocalRollTexts
namespace TaxLaw.StateProcedureCompletingLocalRollLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | completingLocalRoll (facts : CompletingLocalRollQuestion)
  | regulatedLocalAssets (facts : RegulatedLocalAssetsQuestion)
  | evidenceOnGroundLease (facts : EvidenceOnGroundLeaseQuestion)
  | agriculturalInstruments (facts : AgriculturalInstrumentsQuestion)
  | incomeAndNonrenewal (facts : IncomeAndNonrenewalQuestion)
  | habitatAndRangeland (facts : HabitatAndRangelandQuestion)
  | productiveTimberIncome (facts : ProductiveTimberIncomeQuestion)
  | productionZoneValuation (facts : ProductionZoneValuationQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | completingLocalRoll (v : Judgments RegionalEffect)
  | regulatedLocalAssets (v : Judgments RegionalEffect)
  | evidenceOnGroundLease (v : Judgments RegionalEffect)
  | agriculturalInstruments (v : Judgments RegionalEffect)
  | incomeAndNonrenewal (v : Judgments RegionalEffect)
  | habitatAndRangeland (v : Judgments RegionalEffect)
  | productiveTimberIncome (v : Judgments RegionalEffect)
  | productionZoneValuation (v : Judgments RegionalEffect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .completingLocalRoll x => ByText.fromRule .completingLocalRoll
      (ReturnsAndCollectionLaw.resolve (completingLocalRollRule c.label) x) _ (completingLocalRoll_cases c.label x)
  | .regulatedLocalAssets x => ByText.fromRule .regulatedLocalAssets
      (ReturnsAndCollectionLaw.resolve (regulatedLocalAssetsRule c.label) x) _ (regulatedLocalAssets_cases c.label x)
  | .evidenceOnGroundLease x => ByText.fromRule .evidenceOnGroundLease
      (ReturnsAndCollectionLaw.resolve (evidenceOnGroundLeaseRule c.label) x) _ (evidenceOnGroundLease_cases c.label x)
  | .agriculturalInstruments x => ByText.fromRule .agriculturalInstruments
      (ReturnsAndCollectionLaw.resolve (agriculturalInstrumentsRule c.label) x) _ (agriculturalInstruments_cases c.label x)
  | .incomeAndNonrenewal x => ByText.fromRule .incomeAndNonrenewal
      (ReturnsAndCollectionLaw.resolve (incomeAndNonrenewalRule c.label) x) _ (incomeAndNonrenewal_cases c.label x)
  | .habitatAndRangeland x => ByText.fromRule .habitatAndRangeland
      (ReturnsAndCollectionLaw.resolve (habitatAndRangelandRule c.label) x) _ (habitatAndRangeland_cases c.label x)
  | .productiveTimberIncome x => ByText.fromRule .productiveTimberIncome
      (ReturnsAndCollectionLaw.resolve (productiveTimberIncomeRule c.label) x) _ (productiveTimberIncome_cases c.label x)
  | .productionZoneValuation x => ByText.fromRule .productionZoneValuation
      (ReturnsAndCollectionLaw.resolve (productionZoneValuationRule c.label) x) _ (productionZoneValuation_cases c.label x)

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
end TaxLaw.StateProcedureCompletingLocalRollLaw
