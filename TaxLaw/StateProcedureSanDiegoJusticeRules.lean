import TaxLaw.CaliforniaDeficiencyPeriods
import TaxLaw.CaliforniaEitcInformation
import TaxLaw.CaliforniaIncomeInterest
import TaxLaw.CaliforniaPaymentObligations
import TaxLaw.CaliforniaProposedAssessmentAdjustments
import TaxLaw.CaliforniaSecondaryTaxes
import TaxLaw.CaliforniaTaxInsolvency
import TaxLaw.CountyAndDistrictAdministration
import TaxLaw.CourtOrderedDistrictRefunds
import TaxLaw.DigitalAndPhysicalSourcing
import TaxLaw.DirectPurchaserPayments
import TaxLaw.DistrictInvoiceRules
import TaxLaw.DistrictPublicPurposeTaxes
import TaxLaw.FranchiseJeopardyAssessment
import TaxLaw.IncomeCreditsAndCollectionLimit
import TaxLaw.StateProcedureSanDiegoJusticeTexts
import TaxLaw.StateTimelinessCharges
namespace TaxLaw.StateProcedureSanDiegoJusticeLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | sanDiegoJustice (facts : SanDiegoJusticeQuestion)
  | regionalTransitAndMeasureH (facts : RegionalTransitAndMeasureHQuestion)
  | placeOfTaxableEvent (facts : PlaceOfTaxableEventQuestion)
  | directUsePayment (facts : DirectUsePaymentQuestion)
  | assumedRetailLiability (facts : AssumedRetailLiabilityQuestion)
  | localSalesAndUse (facts : LocalSalesAndUseQuestion)
  | localAdministrativeRights (facts : LocalAdministrativeRightsQuestion)
  | localServiceCosts (facts : LocalServiceCostsQuestion)
  | countyAdministrationTerm (facts : CountyAdministrationTermQuestion)
  | districtTaxInvalidity (facts : DistrictTaxInvalidityQuestion)
  | assessmentAndInformation (facts : AssessmentAndInformationQuestion)
  | heldTaxDeposits (facts : HeldTaxDepositsQuestion)
  | excessClaimedCredits (facts : ExcessClaimedCreditsQuestion)
  | secondaryIncomeLiability (facts : SecondaryIncomeLiabilityQuestion)
  | receivershipAndBankruptcy (facts : ReceivershipAndBankruptcyQuestion)
  | cashJeopardy (facts : CashJeopardyQuestion)
  | threatenedIncomeCollection (facts : ThreatenedIncomeCollectionQuestion)
  | expeditedIncomeRelief (facts : ExpeditedIncomeReliefQuestion)
  | eitcPublicInformation (facts : EitcPublicInformationQuestion)
  | incomePaymentObligations (facts : IncomePaymentObligationsQuestion)
  | jointIncomeTaxRelief (facts : JointIncomeTaxReliefQuestion)
  | incomeInterestClock (facts : IncomeInterestClockQuestion)
  | satisfactionByCredit (facts : SatisfactionByCreditQuestion)
  | taxYearCollection (facts : TaxYearCollectionQuestion)
  | timelinessCharges (facts : TimelinessChargesQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | sanDiegoJustice (v : Judgments Effect)
  | regionalTransitAndMeasureH (v : Judgments Effect)
  | placeOfTaxableEvent (v : Judgments LocationEffect)
  | directUsePayment (v : Judgments PaymentEffect)
  | assumedRetailLiability (v : Judgments Effect)
  | localSalesAndUse (v : Judgments DistrictTaxEffect)
  | localAdministrativeRights (v : Judgments RegionalEffect)
  | localServiceCosts (v : Judgments RegionalEffect)
  | countyAdministrationTerm (v : Judgments RegionalEffect)
  | districtTaxInvalidity (v : Judgments RegionalEffect)
  | assessmentAndInformation (v : Judgments Effect)
  | heldTaxDeposits (v : Judgments TaxDepositEffect)
  | excessClaimedCredits (v : Judgments Effect)
  | secondaryIncomeLiability (v : Judgments Effect)
  | receivershipAndBankruptcy (v : Judgments Effect)
  | cashJeopardy (v : Judgments RegionalEffect)
  | threatenedIncomeCollection (v : Judgments RegionalEffect)
  | expeditedIncomeRelief (v : Judgments Effect)
  | eitcPublicInformation (v : Judgments Effect)
  | incomePaymentObligations (v : Judgments Effect)
  | jointIncomeTaxRelief (v : Judgments RegionalEffect)
  | incomeInterestClock (v : Judgments Effect)
  | satisfactionByCredit (v : Judgments Effect)
  | taxYearCollection (v : Judgments Effect)
  | timelinessCharges (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .sanDiegoJustice x => ByText.fromRule .sanDiegoJustice
      (ReturnsAndCollectionLaw.resolve (sanDiegoJusticeRule c.label) x) _ (sanDiegoJustice_cases c.label x)
  | .regionalTransitAndMeasureH x => ByText.fromRule .regionalTransitAndMeasureH
      (ReturnsAndCollectionLaw.resolve (regionalTransitAndMeasureHRule c.label) x) _ (regionalTransitAndMeasureH_cases c.label x)
  | .placeOfTaxableEvent x => ByText.fromRule .placeOfTaxableEvent
      (ReturnsAndCollectionLaw.resolve (placeOfTaxableEventRule c.label) x) _ (placeOfTaxableEvent_cases c.label x)
  | .directUsePayment x => ByText.fromRule .directUsePayment
      (ReturnsAndCollectionLaw.resolve (directUsePaymentRule c.label) x) _ (directUsePayment_cases c.label x)
  | .assumedRetailLiability x => ByText.fromRule .assumedRetailLiability
      (ReturnsAndCollectionLaw.resolve (assumedRetailLiabilityRule c.label) x) _ (assumedRetailLiability_cases c.label x)
  | .localSalesAndUse x => ByText.fromRule .localSalesAndUse
      (ReturnsAndCollectionLaw.resolve (localSalesAndUseRule c.label) x) _ (localSalesAndUse_cases c.label x)
  | .localAdministrativeRights x => ByText.fromRule .localAdministrativeRights
      (ReturnsAndCollectionLaw.resolve (localAdministrativeRightsRule c.label) x) _ (localAdministrativeRights_cases c.label x)
  | .localServiceCosts x => ByText.fromRule .localServiceCosts
      (ReturnsAndCollectionLaw.resolve (localServiceCostsRule c.label) x) _ (localServiceCosts_cases c.label x)
  | .countyAdministrationTerm x => ByText.fromRule .countyAdministrationTerm
      (ReturnsAndCollectionLaw.resolve (countyAdministrationTermRule c.label) x) _ (countyAdministrationTerm_cases c.label x)
  | .districtTaxInvalidity x => ByText.fromRule .districtTaxInvalidity
      (ReturnsAndCollectionLaw.resolve (districtTaxInvalidityRule c.label) x) _ (districtTaxInvalidity_cases c.label x)
  | .assessmentAndInformation x => ByText.fromRule .assessmentAndInformation
      (ReturnsAndCollectionLaw.resolve (assessmentAndInformationRule c.label) x) _ (assessmentAndInformation_cases c.label x)
  | .heldTaxDeposits x => ByText.fromRule .heldTaxDeposits
      (ReturnsAndCollectionLaw.resolve (heldTaxDepositsRule c.label) x) _ (heldTaxDeposits_cases c.label x)
  | .excessClaimedCredits x => ByText.fromRule .excessClaimedCredits
      (ReturnsAndCollectionLaw.resolve (excessClaimedCreditsRule c.label) x) _ (excessClaimedCredits_cases c.label x)
  | .secondaryIncomeLiability x => ByText.fromRule .secondaryIncomeLiability
      (ReturnsAndCollectionLaw.resolve (secondaryIncomeLiabilityRule c.label) x) _ (secondaryIncomeLiability_cases c.label x)
  | .receivershipAndBankruptcy x => ByText.fromRule .receivershipAndBankruptcy
      (ReturnsAndCollectionLaw.resolve (receivershipAndBankruptcyRule c.label) x) _ (receivershipAndBankruptcy_cases c.label x)
  | .cashJeopardy x => ByText.fromRule .cashJeopardy
      (ReturnsAndCollectionLaw.resolve (cashJeopardyRule c.label) x) _ (cashJeopardy_cases c.label x)
  | .threatenedIncomeCollection x => ByText.fromRule .threatenedIncomeCollection
      (ReturnsAndCollectionLaw.resolve (threatenedIncomeCollectionRule c.label) x) _ (threatenedIncomeCollection_cases c.label x)
  | .expeditedIncomeRelief x => ByText.fromRule .expeditedIncomeRelief
      (ReturnsAndCollectionLaw.resolve (expeditedIncomeReliefRule c.label) x) _ (expeditedIncomeRelief_cases c.label x)
  | .eitcPublicInformation x => ByText.fromRule .eitcPublicInformation
      (ReturnsAndCollectionLaw.resolve (eitcPublicInformationRule c.label) x) _ (eitcPublicInformation_cases c.label x)
  | .incomePaymentObligations x => ByText.fromRule .incomePaymentObligations
      (ReturnsAndCollectionLaw.resolve (incomePaymentObligationsRule c.label) x) _ (incomePaymentObligations_cases c.label x)
  | .jointIncomeTaxRelief x => ByText.fromRule .jointIncomeTaxRelief
      (ReturnsAndCollectionLaw.resolve (jointIncomeTaxReliefRule c.label) x) _ (jointIncomeTaxRelief_cases c.label x)
  | .incomeInterestClock x => ByText.fromRule .incomeInterestClock
      (ReturnsAndCollectionLaw.resolve (incomeInterestClockRule c.label) x) _ (incomeInterestClock_cases c.label x)
  | .satisfactionByCredit x => ByText.fromRule .satisfactionByCredit
      (ReturnsAndCollectionLaw.resolve (satisfactionByCreditRule c.label) x) _ (satisfactionByCredit_cases c.label x)
  | .taxYearCollection x => ByText.fromRule .taxYearCollection
      (ReturnsAndCollectionLaw.resolve (taxYearCollectionRule c.label) x) _ (taxYearCollection_cases c.label x)
  | .timelinessCharges x => ByText.fromRule .timelinessCharges
      (ReturnsAndCollectionLaw.resolve (timelinessChargesRule c.label) x) _ (timelinessCharges_cases c.label x)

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
end TaxLaw.StateProcedureSanDiegoJusticeLaw
