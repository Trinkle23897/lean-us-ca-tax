import TaxLaw.CountyDisasterFunding
import TaxLaw.CourtCostsAndAssessments
import TaxLaw.ExcisePartiesInCollection
import TaxLaw.GovernmentAccessToTaxRecords
import TaxLaw.StateProcedureHistoricalCountyAidTexts
namespace TaxLaw.StateProcedureHistoricalCountyAidLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | historicalCountyAid (facts : HistoricalCountyAidQuestion)
  | disasterInstallment (facts : DisasterInstallmentQuestion)
  | tradingSpouse (facts : TradingSpouseQuestion)
  | unremittedWageLevies (facts : UnremittedWageLeviesQuestion)
  | purchaserClearanceClock (facts : PurchaserClearanceClockQuestion)
  | refundPartyConditions (facts : RefundPartyConditionsQuestion)
  | merchantUtilityAudit (facts : MerchantUtilityAuditQuestion)
  | criminalCourtBalance (facts : CriminalCourtBalanceQuestion)
  | civilProceedingCosts (facts : CivilProceedingCostsQuestion)
  | fuelAgencies (facts : FuelAgenciesQuestion)
  | exciseConfidentiality (facts : ExciseConfidentialityQuestion)
  | publicDebtorLists (facts : PublicDebtorListsQuestion)
  | listedDebtorData (facts : ListedDebtorDataQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | historicalCountyAid (v : Judgments Effect)
  | disasterInstallment (v : Judgments Effect)
  | tradingSpouse (v : Judgments Effect)
  | unremittedWageLevies (v : Judgments Effect)
  | purchaserClearanceClock (v : Judgments Effect)
  | refundPartyConditions (v : Judgments Effect)
  | merchantUtilityAudit (v : Judgments Effect)
  | criminalCourtBalance (v : Judgments Effect)
  | civilProceedingCosts (v : Judgments Effect)
  | fuelAgencies (v : Judgments Effect)
  | exciseConfidentiality (v : Judgments Effect)
  | publicDebtorLists (v : Judgments Effect)
  | listedDebtorData (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .historicalCountyAid x => ByText.fromRule .historicalCountyAid
      (ReturnsAndCollectionLaw.resolve (historicalCountyAidRule c.label) x) _ (historicalCountyAid_cases c.label x)
  | .disasterInstallment x => ByText.fromRule .disasterInstallment
      (ReturnsAndCollectionLaw.resolve (disasterInstallmentRule c.label) x) _ (disasterInstallment_cases c.label x)
  | .tradingSpouse x => ByText.fromRule .tradingSpouse
      (ReturnsAndCollectionLaw.resolve (tradingSpouseRule c.label) x) _ (tradingSpouse_cases c.label x)
  | .unremittedWageLevies x => ByText.fromRule .unremittedWageLevies
      (ReturnsAndCollectionLaw.resolve (unremittedWageLeviesRule c.label) x) _ (unremittedWageLevies_cases c.label x)
  | .purchaserClearanceClock x => ByText.fromRule .purchaserClearanceClock
      (ReturnsAndCollectionLaw.resolve (purchaserClearanceClockRule c.label) x) _ (purchaserClearanceClock_cases c.label x)
  | .refundPartyConditions x => ByText.fromRule .refundPartyConditions
      (ReturnsAndCollectionLaw.resolve (refundPartyConditionsRule c.label) x) _ (refundPartyConditions_cases c.label x)
  | .merchantUtilityAudit x => ByText.fromRule .merchantUtilityAudit
      (ReturnsAndCollectionLaw.resolve (merchantUtilityAuditRule c.label) x) _ (merchantUtilityAudit_cases c.label x)
  | .criminalCourtBalance x => ByText.fromRule .criminalCourtBalance
      (ReturnsAndCollectionLaw.resolve (criminalCourtBalanceRule c.label) x) _ (criminalCourtBalance_cases c.label x)
  | .civilProceedingCosts x => ByText.fromRule .civilProceedingCosts
      (ReturnsAndCollectionLaw.resolve (civilProceedingCostsRule c.label) x) _ (civilProceedingCosts_cases c.label x)
  | .fuelAgencies x => ByText.fromRule .fuelAgencies
      (ReturnsAndCollectionLaw.resolve (fuelAgenciesRule c.label) x) _ (fuelAgencies_cases c.label x)
  | .exciseConfidentiality x => ByText.fromRule .exciseConfidentiality
      (ReturnsAndCollectionLaw.resolve (exciseConfidentialityRule c.label) x) _ (exciseConfidentiality_cases c.label x)
  | .publicDebtorLists x => ByText.fromRule .publicDebtorLists
      (ReturnsAndCollectionLaw.resolve (publicDebtorListsRule c.label) x) _ (publicDebtorLists_cases c.label x)
  | .listedDebtorData x => ByText.fromRule .listedDebtorData
      (ReturnsAndCollectionLaw.resolve (listedDebtorDataRule c.label) x) _ (listedDebtorData_cases c.label x)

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
end TaxLaw.StateProcedureHistoricalCountyAidLaw
