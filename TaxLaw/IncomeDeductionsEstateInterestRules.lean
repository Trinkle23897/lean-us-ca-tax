import TaxLaw.AgencySurchargeBook
import TaxLaw.CountyProceedingBook
import TaxLaw.EstateElectionQueries
import TaxLaw.ExemptBodyFiling
import TaxLaw.FiduciaryDispositionLaw
import TaxLaw.IncomeDeductionsEstateInterestTexts
import TaxLaw.InterstateAndPartnershipLaw
import TaxLaw.OperatingTaxOnRegister
import TaxLaw.PersonalTaxConstruction
import TaxLaw.PropertyDeathQueries
import TaxLaw.RefundSuitProvisions
import TaxLaw.RuralEstateBook
namespace TaxLaw.IncomeDeductionsEstateInterestLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | estateInterest (facts : PropertyDeathTest)
  | propertyElection (facts : DeathValuationChoice)
  | qualifiedUse (facts : QualifiedLand)
  | localProceeding (facts : LocalProceeding)
  | agencyAssessment (facts : SurchargeProceeding)
  | exemptReport (facts : AnnualAuthority)
  | refundLimit (facts : RefundPeriods)
  | stateTaxFrame (facts : PersonalFrame)
  | trustBranches (facts : FiduciaryDisposition)
  | sourceAndShare (facts : OwnerMovingStates)
  | localEntities (facts : OperatingTaxFacts)
  | inventoryEstate (facts : EstateWithAssets)
  | compareDeathValues (facts : ValuationChoice)
  | farmElection (facts : RuralReturn)
  | organizationFiling (facts : ExemptReports)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | estateInterest (v : Judgments Effect)
  | propertyElection (v : Judgments Effect)
  | qualifiedUse (v : Judgments Effect)
  | localProceeding (v : Judgments Effect)
  | agencyAssessment (v : Judgments Effect)
  | exemptReport (v : Judgments Effect)
  | refundLimit (v : Judgments Effect)
  | stateTaxFrame (v : Judgments Effect)
  | trustBranches (v : Judgments Effect)
  | sourceAndShare (v : Judgments Effect)
  | localEntities (v : Judgments Effect)
  | inventoryEstate (v : AssetTax)
  | compareDeathValues (v : ValuationResult)
  | farmElection (v : LandTax)
  | organizationFiling (v : FilingPair)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .estateInterest x => ByText.fromRule .estateInterest
      (ReturnsAndCollectionLaw.resolve (estateInterestRule c.label) x) _ (estateInterest_cases c.label x)
  | .propertyElection x => ByText.fromRule .propertyElection
      (ReturnsAndCollectionLaw.resolve (propertyElectionRule c.label) x) _ (propertyElection_cases c.label x)
  | .qualifiedUse x => ByText.fromRule .qualifiedUse
      (ReturnsAndCollectionLaw.resolve (qualifiedUseRule c.label) x) _ (qualifiedUse_cases c.label x)
  | .localProceeding x => ByText.fromRule .localProceeding
      (ReturnsAndCollectionLaw.resolve (localProceedingRule c.label) x) _ (localProceeding_cases c.label x)
  | .agencyAssessment x => ByText.fromRule .agencyAssessment
      (ReturnsAndCollectionLaw.resolve (agencyAssessmentRule c.label) x) _ (agencyAssessment_cases c.label x)
  | .exemptReport x => ByText.fromRule .exemptReport
      (ReturnsAndCollectionLaw.resolve (exemptReportRule c.label) x) _ (exemptReport_cases c.label x)
  | .refundLimit x => ByText.fromRule .refundLimit
      (ReturnsAndCollectionLaw.resolve (refundLimitRule c.label) x) _ (refundLimit_cases c.label x)
  | .stateTaxFrame x => ByText.fromRule .stateTaxFrame
      (ReturnsAndCollectionLaw.resolve (stateTaxFrameRule c.label) x) _ (stateTaxFrame_cases c.label x)
  | .trustBranches x => ByText.fromRule .trustBranches
      (ReturnsAndCollectionLaw.resolve (trustBranchesRule c.label) x) _ (trustBranches_cases c.label x)
  | .sourceAndShare x => ByText.fromRule .sourceAndShare
      (ReturnsAndCollectionLaw.resolve (sourceAndShareRule c.label) x) _ (sourceAndShare_cases c.label x)
  | .localEntities x => ByText.fromRule .localEntities
      (ReturnsAndCollectionLaw.resolve (localEntitiesRule c.label) x) _ (localEntities_cases c.label x)
  | .inventoryEstate x => ByText.fromRule .inventoryEstate
      (ReturnsAndCollectionLaw.resolve (inventoryEstateRule c.label) x) _ (inventoryEstate_cases c.label x)
  | .compareDeathValues x => ByText.fromRule .compareDeathValues
      (ReturnsAndCollectionLaw.resolve (compareDeathValuesRule c.label) x) _ (compareDeathValues_cases c.label x)
  | .farmElection x => ByText.fromRule .farmElection
      (ReturnsAndCollectionLaw.resolve (farmElectionRule c.label) x) _ (farmElection_cases c.label x)
  | .organizationFiling x => ByText.fromRule .organizationFiling
      (ReturnsAndCollectionLaw.resolve (organizationFilingRule c.label) x) _ (organizationFiling_cases c.label x)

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
end TaxLaw.IncomeDeductionsEstateInterestLaw
