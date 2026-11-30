import TaxLaw.AffordableDevelopmentRelief
import TaxLaw.BusinessCreditsMovablePropertyTexts
import TaxLaw.CountyAssessmentAdministration
import TaxLaw.ExhibitionsPlantingsAndVessels
import TaxLaw.RegionalAndRailwayShares
import TaxLaw.WelfareHousingClaims
namespace TaxLaw.BusinessCreditsMovablePropertyLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | movableProperty (facts : MovablePropertyQuestion)
  | assessmentCalendar (facts : AssessmentCalendarQuestion)
  | utilityAllocation (facts : UtilityAllocationQuestion)
  | areaDistribution (facts : AreaDistributionQuestion)
  | welfareAssets (facts : WelfareAssetsQuestion)
  | developmentRelief (facts : DevelopmentReliefQuestion)
  | welfareHousing (facts : WelfareHousingQuestion)
  | housingEvidence (facts : HousingEvidenceQuestion)
  | movablePropertyCalc (facts : MovableAssessmentFacts)
  | assessmentCalendarCalc (facts : CountyProceedingFacts)
  | utilityAllocationCalc (facts : CountyUtilityData)
  | areaDistributionCalc (facts : HistoricalAndRailAllocation)
  | welfareAssetsCalc (facts : NonprofitAssetFacts)
  | developmentReliefCalc (facts : AffordableDevelopmentFacts)
  | welfareHousingCalc (facts : WelfareHousing)
  | housingEvidenceCalc (facts : HousingClaimInputs)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | movableProperty (v : Judgments TradeEffect)
  | assessmentCalendar (v : Judgments TradeEffect)
  | utilityAllocation (v : Judgments TradeEffect)
  | areaDistribution (v : Judgments TradeEffect)
  | welfareAssets (v : Judgments TradeEffect)
  | developmentRelief (v : Judgments TradeEffect)
  | welfareHousing (v : Judgments TradeEffect)
  | housingEvidence (v : Judgments TradeEffect)
  | movablePropertyCalc (v : SpecialPropertyAssessment)
  | assessmentCalendarCalc (v : CountyAdministrativeResult)
  | utilityAllocationCalc (v : UnitaryDistribution)
  | areaDistributionCalc (v : SpecialCountyProceeds)
  | welfareAssetsCalc (v : WelfareQualification)
  | developmentReliefCalc (v : DevelopmentDecision)
  | welfareHousingCalc (v : WelfareTaxDecision)
  | housingEvidenceCalc (v : HousingClaimResult)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .movableProperty x => ByText.fromRule .movableProperty
      (ReturnsAndCollectionLaw.resolve (movablePropertyRule c.label) x) _ (movableProperty_cases c.label x)
  | .assessmentCalendar x => ByText.fromRule .assessmentCalendar
      (ReturnsAndCollectionLaw.resolve (assessmentCalendarRule c.label) x) _ (assessmentCalendar_cases c.label x)
  | .utilityAllocation x => ByText.fromRule .utilityAllocation
      (ReturnsAndCollectionLaw.resolve (utilityAllocationRule c.label) x) _ (utilityAllocation_cases c.label x)
  | .areaDistribution x => ByText.fromRule .areaDistribution
      (ReturnsAndCollectionLaw.resolve (areaDistributionRule c.label) x) _ (areaDistribution_cases c.label x)
  | .welfareAssets x => ByText.fromRule .welfareAssets
      (ReturnsAndCollectionLaw.resolve (welfareAssetsRule c.label) x) _ (welfareAssets_cases c.label x)
  | .developmentRelief x => ByText.fromRule .developmentRelief
      (ReturnsAndCollectionLaw.resolve (developmentReliefRule c.label) x) _ (developmentRelief_cases c.label x)
  | .welfareHousing x => ByText.fromRule .welfareHousing
      (ReturnsAndCollectionLaw.resolve (welfareHousingRule c.label) x) _ (welfareHousing_cases c.label x)
  | .housingEvidence x => ByText.fromRule .housingEvidence
      (ReturnsAndCollectionLaw.resolve (housingEvidenceRule c.label) x) _ (housingEvidence_cases c.label x)
  | .movablePropertyCalc x => ByText.fromRule .movablePropertyCalc
      (ReturnsAndCollectionLaw.resolve (movablePropertyCalcRule c.label) x) _ (movablePropertyCalc_exact c.label x)
  | .assessmentCalendarCalc x => ByText.fromRule .assessmentCalendarCalc
      (ReturnsAndCollectionLaw.resolve (assessmentCalendarCalcRule c.label) x) _ (assessmentCalendarCalc_exact c.label x)
  | .utilityAllocationCalc x => ByText.fromRule .utilityAllocationCalc
      (ReturnsAndCollectionLaw.resolve (utilityAllocationCalcRule c.label) x) _ (utilityAllocationCalc_exact c.label x)
  | .areaDistributionCalc x => ByText.fromRule .areaDistributionCalc
      (ReturnsAndCollectionLaw.resolve (areaDistributionCalcRule c.label) x) _ (areaDistributionCalc_exact c.label x)
  | .welfareAssetsCalc x => ByText.fromRule .welfareAssetsCalc
      (ReturnsAndCollectionLaw.resolve (welfareAssetsCalcRule c.label) x) _ (welfareAssetsCalc_exact c.label x)
  | .developmentReliefCalc x => ByText.fromRule .developmentReliefCalc
      (ReturnsAndCollectionLaw.resolve (developmentReliefCalcRule c.label) x) _ (developmentReliefCalc_exact c.label x)
  | .welfareHousingCalc x => ByText.fromRule .welfareHousingCalc
      (ReturnsAndCollectionLaw.resolve (welfareHousingCalcRule c.label) x) _ (welfareHousingCalc_exact c.label x)
  | .housingEvidenceCalc x => ByText.fromRule .housingEvidenceCalc
      (ReturnsAndCollectionLaw.resolve (housingEvidenceCalcRule c.label) x) _ (housingEvidenceCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsMovablePropertyLaw
