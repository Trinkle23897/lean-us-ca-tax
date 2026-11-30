import TaxLaw.CommunityPropertyFiling
import TaxLaw.CountyBusinesses
import TaxLaw.CountyExemptProperty
import TaxLaw.HistoricalLocalRefund
import TaxLaw.IncomeDeductionsSeniorCountyTexts
import TaxLaw.LocalFinanceAndPaint
import TaxLaw.MotorCarrierDuties
import TaxLaw.ParcelVeteranDeadlines
import TaxLaw.PropertyRollDeclaration
import TaxLaw.ResidenceCountyLien
import TaxLaw.SpecifiedSettlementLevy
import TaxLaw.TemporaryLocalOccupancy
import TaxLaw.UniformLocalTax
namespace TaxLaw.IncomeDeductionsSeniorCountyLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | seniorCounty (facts : ResidenceCountyLienFacts)
  | fundSurcharge (facts : SpecifiedSettlementLevyFacts)
  | roomsTax (facts : TemporaryLocalOccupancyFacts)
  | commercialLicenses (facts : CountyBusinessesFacts)
  | countyPurposes (facts : LocalFinanceAndPaintFacts)
  | uniformBills (facts : UniformLocalTaxFacts)
  | hauling (facts : MotorCarrierDutiesFacts)
  | aerospaceAwards (facts : HistoricalLocalRefundFacts)
  | claimLien (facts : PropertyRollDeclarationFacts)
  | veteranFiling (facts : ParcelVeteranDeadlinesFacts)
  | localOrganization (facts : CountyExemptPropertyFacts)
  | fiscalConcession (facts : CommunityPropertyFilingFacts)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | seniorCounty (v : Judgments Effect)
  | fundSurcharge (v : Judgments Effect)
  | roomsTax (v : Judgments Effect)
  | commercialLicenses (v : Judgments Effect)
  | countyPurposes (v : Judgments Effect)
  | uniformBills (v : Judgments Effect)
  | hauling (v : Judgments Effect)
  | aerospaceAwards (v : Judgments Effect)
  | claimLien (v : Judgments Effect)
  | veteranFiling (v : Judgments Effect)
  | localOrganization (v : Judgments Effect)
  | fiscalConcession (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .seniorCounty x => ByText.fromRule .seniorCounty
      (ReturnsAndCollectionLaw.resolve (seniorCountyRule c.label) x) _ (seniorCounty_cases c.label x)
  | .fundSurcharge x => ByText.fromRule .fundSurcharge
      (ReturnsAndCollectionLaw.resolve (fundSurchargeRule c.label) x) _ (fundSurcharge_cases c.label x)
  | .roomsTax x => ByText.fromRule .roomsTax
      (ReturnsAndCollectionLaw.resolve (roomsTaxRule c.label) x) _ (roomsTax_cases c.label x)
  | .commercialLicenses x => ByText.fromRule .commercialLicenses
      (ReturnsAndCollectionLaw.resolve (commercialLicensesRule c.label) x) _ (commercialLicenses_cases c.label x)
  | .countyPurposes x => ByText.fromRule .countyPurposes
      (ReturnsAndCollectionLaw.resolve (countyPurposesRule c.label) x) _ (countyPurposes_cases c.label x)
  | .uniformBills x => ByText.fromRule .uniformBills
      (ReturnsAndCollectionLaw.resolve (uniformBillsRule c.label) x) _ (uniformBills_cases c.label x)
  | .hauling x => ByText.fromRule .hauling
      (ReturnsAndCollectionLaw.resolve (haulingRule c.label) x) _ (hauling_cases c.label x)
  | .aerospaceAwards x => ByText.fromRule .aerospaceAwards
      (ReturnsAndCollectionLaw.resolve (aerospaceAwardsRule c.label) x) _ (aerospaceAwards_cases c.label x)
  | .claimLien x => ByText.fromRule .claimLien
      (ReturnsAndCollectionLaw.resolve (claimLienRule c.label) x) _ (claimLien_cases c.label x)
  | .veteranFiling x => ByText.fromRule .veteranFiling
      (ReturnsAndCollectionLaw.resolve (veteranFilingRule c.label) x) _ (veteranFiling_cases c.label x)
  | .localOrganization x => ByText.fromRule .localOrganization
      (ReturnsAndCollectionLaw.resolve (localOrganizationRule c.label) x) _ (localOrganization_cases c.label x)
  | .fiscalConcession x => ByText.fromRule .fiscalConcession
      (ReturnsAndCollectionLaw.resolve (fiscalConcessionRule c.label) x) _ (fiscalConcession_cases c.label x)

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
end TaxLaw.IncomeDeductionsSeniorCountyLaw
