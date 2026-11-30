import TaxLaw.AbroadEstateAccounts
import TaxLaw.AllocationAmongOwners
import TaxLaw.AssetAndSalesRules
import TaxLaw.BequestsAndExpenses
import TaxLaw.CapitalLossDeductions
import TaxLaw.CostsThroughPlacement
import TaxLaw.DepreciationAcrossSales
import TaxLaw.DispositionAssetCharacter
import TaxLaw.FamilyEducationPrograms
import TaxLaw.IncomeDeductionsFamilyContributionsTexts
import TaxLaw.IndividualSavingsDeductions
import TaxLaw.InterestInBusinessStock
import TaxLaw.PastDistributionsAndRemainders
import TaxLaw.PropertyBasisToSale
import TaxLaw.RestrictionsOnDeductions
import TaxLaw.SecuritiesAndProtection
import TaxLaw.SelfEmploymentAndWages
import TaxLaw.SplitAndAnnualGifts
import TaxLaw.TaxOnSeparateTrusts
import TaxLaw.TransferRecoveryClauses
import TaxLaw.TrustThroughSurvivor
namespace TaxLaw.IncomeDeductionsFamilyContributionsLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | familyContributions (facts : IndividualSavingsDeductionsFacts)
  | currentCosts (facts : CostsThroughPlacementFacts)
  | deductionLinks (facts : RestrictionsOnDeductionsFacts)
  | dependentPrograms (facts : FamilyEducationProgramsFacts)
  | trustOwners (facts : AllocationAmongOwnersFacts)
  | fiduciaryIncome (facts : TaxOnSeparateTrustsFacts)
  | trustDistributions (facts : PastDistributionsAndRemaindersFacts)
  | successiveBasis (facts : PropertyBasisToSaleFacts)
  | saleAndReplacement (facts : AssetAndSalesRulesFacts)
  | dividendsAndEmployees (facts : InterestInBusinessStockFacts)
  | deferringShareLoss (facts : SecuritiesAndProtectionFacts)
  | lossThroughYears (facts : CapitalLossDeductionsFacts)
  | propertyOfBusiness (facts : DispositionAssetCharacterFacts)
  | costPreviouslyOrdinary (facts : DepreciationAcrossSalesFacts)
  | annualEmployment (facts : SelfEmploymentAndWagesFacts)
  | testamentaryCharges (facts : BequestsAndExpensesFacts)
  | maritalEvents (facts : TrustThroughSurvivorFacts)
  | currentGifts (facts : SplitAndAnnualGiftsFacts)
  | decedentSitus (facts : AbroadEstateAccountsFacts)
  | paidTransfers (facts : TransferRecoveryClausesFacts)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | familyContributions (v : Judgments Effect)
  | currentCosts (v : Judgments Effect)
  | deductionLinks (v : Judgments Effect)
  | dependentPrograms (v : Judgments Effect)
  | trustOwners (v : Judgments Effect)
  | fiduciaryIncome (v : Judgments Effect)
  | trustDistributions (v : Judgments Effect)
  | successiveBasis (v : Judgments Effect)
  | saleAndReplacement (v : Judgments Effect)
  | dividendsAndEmployees (v : Judgments Effect)
  | deferringShareLoss (v : Judgments Effect)
  | lossThroughYears (v : Judgments Effect)
  | propertyOfBusiness (v : Judgments Effect)
  | costPreviouslyOrdinary (v : Judgments Effect)
  | annualEmployment (v : Judgments Effect)
  | testamentaryCharges (v : Judgments Effect)
  | maritalEvents (v : Judgments Effect)
  | currentGifts (v : Judgments Effect)
  | decedentSitus (v : Judgments Effect)
  | paidTransfers (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .familyContributions x => ByText.fromRule .familyContributions
      (ReturnsAndCollectionLaw.resolve (familyContributionsRule c.label) x) _ (familyContributions_cases c.label x)
  | .currentCosts x => ByText.fromRule .currentCosts
      (ReturnsAndCollectionLaw.resolve (currentCostsRule c.label) x) _ (currentCosts_cases c.label x)
  | .deductionLinks x => ByText.fromRule .deductionLinks
      (ReturnsAndCollectionLaw.resolve (deductionLinksRule c.label) x) _ (deductionLinks_cases c.label x)
  | .dependentPrograms x => ByText.fromRule .dependentPrograms
      (ReturnsAndCollectionLaw.resolve (dependentProgramsRule c.label) x) _ (dependentPrograms_cases c.label x)
  | .trustOwners x => ByText.fromRule .trustOwners
      (ReturnsAndCollectionLaw.resolve (trustOwnersRule c.label) x) _ (trustOwners_cases c.label x)
  | .fiduciaryIncome x => ByText.fromRule .fiduciaryIncome
      (ReturnsAndCollectionLaw.resolve (fiduciaryIncomeRule c.label) x) _ (fiduciaryIncome_cases c.label x)
  | .trustDistributions x => ByText.fromRule .trustDistributions
      (ReturnsAndCollectionLaw.resolve (trustDistributionsRule c.label) x) _ (trustDistributions_cases c.label x)
  | .successiveBasis x => ByText.fromRule .successiveBasis
      (ReturnsAndCollectionLaw.resolve (successiveBasisRule c.label) x) _ (successiveBasis_cases c.label x)
  | .saleAndReplacement x => ByText.fromRule .saleAndReplacement
      (ReturnsAndCollectionLaw.resolve (saleAndReplacementRule c.label) x) _ (saleAndReplacement_cases c.label x)
  | .dividendsAndEmployees x => ByText.fromRule .dividendsAndEmployees
      (ReturnsAndCollectionLaw.resolve (dividendsAndEmployeesRule c.label) x) _ (dividendsAndEmployees_cases c.label x)
  | .deferringShareLoss x => ByText.fromRule .deferringShareLoss
      (ReturnsAndCollectionLaw.resolve (deferringShareLossRule c.label) x) _ (deferringShareLoss_cases c.label x)
  | .lossThroughYears x => ByText.fromRule .lossThroughYears
      (ReturnsAndCollectionLaw.resolve (lossThroughYearsRule c.label) x) _ (lossThroughYears_cases c.label x)
  | .propertyOfBusiness x => ByText.fromRule .propertyOfBusiness
      (ReturnsAndCollectionLaw.resolve (propertyOfBusinessRule c.label) x) _ (propertyOfBusiness_cases c.label x)
  | .costPreviouslyOrdinary x => ByText.fromRule .costPreviouslyOrdinary
      (ReturnsAndCollectionLaw.resolve (costPreviouslyOrdinaryRule c.label) x) _ (costPreviouslyOrdinary_cases c.label x)
  | .annualEmployment x => ByText.fromRule .annualEmployment
      (ReturnsAndCollectionLaw.resolve (annualEmploymentRule c.label) x) _ (annualEmployment_cases c.label x)
  | .testamentaryCharges x => ByText.fromRule .testamentaryCharges
      (ReturnsAndCollectionLaw.resolve (testamentaryChargesRule c.label) x) _ (testamentaryCharges_cases c.label x)
  | .maritalEvents x => ByText.fromRule .maritalEvents
      (ReturnsAndCollectionLaw.resolve (maritalEventsRule c.label) x) _ (maritalEvents_cases c.label x)
  | .currentGifts x => ByText.fromRule .currentGifts
      (ReturnsAndCollectionLaw.resolve (currentGiftsRule c.label) x) _ (currentGifts_cases c.label x)
  | .decedentSitus x => ByText.fromRule .decedentSitus
      (ReturnsAndCollectionLaw.resolve (decedentSitusRule c.label) x) _ (decedentSitus_cases c.label x)
  | .paidTransfers x => ByText.fromRule .paidTransfers
      (ReturnsAndCollectionLaw.resolve (paidTransfersRule c.label) x) _ (paidTransfers_cases c.label x)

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
end TaxLaw.IncomeDeductionsFamilyContributionsLaw
