import TaxLaw.ApplyingYearChanges
import TaxLaw.BooksAndForeignRelatedPayments
import TaxLaw.CapitalRecoveryClauses
import TaxLaw.CharitableTransfersByYear
import TaxLaw.ChildAccountDistribution
import TaxLaw.ContributionExclusions
import TaxLaw.CreditsForWorkHere
import TaxLaw.DeductionsWithCeilings
import TaxLaw.ExpenseElectionsByYear
import TaxLaw.ForgivenPrincipalAndAttributes
import TaxLaw.IdentifyingDeductionsAndDependents
import TaxLaw.InclusionsFromEmployment
import TaxLaw.IncomeDeductionsYearsAndMethodsTexts
import TaxLaw.IncomeReportedByOwners
import TaxLaw.IndividualMinimumAndCarry
import TaxLaw.InsuranceClauses
import TaxLaw.InterestDeductionClauses
import TaxLaw.LandPaymentRemittances
import TaxLaw.LossUnderEachElection
import TaxLaw.MinimumTaxOnFourGroups
import TaxLaw.NoncashPayrollClauses
import TaxLaw.PensionTransactionRules
import TaxLaw.PublicAndIndividualBenefits
import TaxLaw.ReceiptsAndExclusionClauses
import TaxLaw.StateRetirementRulesByYear
import TaxLaw.TradeLossAndShareClauses
import TaxLaw.TradeOrHealthLimits
namespace TaxLaw.IncomeDeductionsYearsAndMethodsLaw
open Lean
open TaxLaw.IncomeDeductionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | yearsAndMethods (facts : YearAndTimingEntry)
  | childAccountActivity (facts : ChildAccountEvent)
  | planParticipantState (facts : RetirementOfResident)
  | benefitTransaction (facts : BenefitTransaction)
  | ownershipReturn (facts : OwnersReport)
  | localWithholding (facts : StateWithholding)
  | workingCredits (facts : CreditsInIndustry)
  | publicGifts (facts : GiftLimitsInState)
  | ownerAMT (facts : PersonalP)
  | itemizerCap (facts : HighBracketsClaim)
  | donationRules (facts : FederalGiving)
  | minimumLedger (facts : PersonalMinimumLedger)
  | bookMinimum (facts : MinimumCorporateTests)
  | filingBase (facts : GrossAndTaxableIncome)
  | taxableTransfers (facts : TaxOnReceipts)
  | disasterLedger (facts : DisasterLossAndLoan)
  | insurancePayments (facts : InsuranceClausesFacts)
  | settlementRoles (facts : ReceiptsAndExclusionClausesFacts)
  | employerBenefits (facts : NoncashPayrollClausesFacts)
  | otherBenefits (facts : PublicAndIndividualBenefitsFacts)
  | dischargeLedgers (facts : ForgivenPrincipalAndAttributesFacts)
  | deductionsByOutlay (facts : TradeOrHealthLimitsFacts)
  | yearlyInterest (facts : InterestDeductionClausesFacts)
  | statutoryRecovery (facts : CapitalRecoveryClausesFacts)
  | electedRecovery (facts : ExpenseElectionsByYearFacts)
  | netOperatingByYear (facts : TradeLossAndShareClausesFacts)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | yearsAndMethods (v : Judgments Effect)
  | childAccountActivity (v : Judgments Effect)
  | planParticipantState (v : Judgments Effect)
  | benefitTransaction (v : Judgments Effect)
  | ownershipReturn (v : Judgments Effect)
  | localWithholding (v : Judgments Effect)
  | workingCredits (v : Judgments Effect)
  | publicGifts (v : Judgments Effect)
  | ownerAMT (v : Judgments Effect)
  | itemizerCap (v : Judgments Effect)
  | donationRules (v : Judgments Effect)
  | minimumLedger (v : Judgments Effect)
  | bookMinimum (v : Judgments Effect)
  | filingBase (v : Judgments Effect)
  | taxableTransfers (v : Judgments Effect)
  | disasterLedger (v : Judgments Effect)
  | insurancePayments (v : Judgments Effect)
  | settlementRoles (v : Judgments Effect)
  | employerBenefits (v : Judgments Effect)
  | otherBenefits (v : Judgments Effect)
  | dischargeLedgers (v : Judgments Effect)
  | deductionsByOutlay (v : Judgments Effect)
  | yearlyInterest (v : Judgments Effect)
  | statutoryRecovery (v : Judgments Effect)
  | electedRecovery (v : Judgments Effect)
  | netOperatingByYear (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .yearsAndMethods x => ByText.fromRule .yearsAndMethods
      (ReturnsAndCollectionLaw.resolve (yearsAndMethodsRule c.label) x) _ (yearsAndMethods_cases c.label x)
  | .childAccountActivity x => ByText.fromRule .childAccountActivity
      (ReturnsAndCollectionLaw.resolve (childAccountActivityRule c.label) x) _ (childAccountActivity_cases c.label x)
  | .planParticipantState x => ByText.fromRule .planParticipantState
      (ReturnsAndCollectionLaw.resolve (planParticipantStateRule c.label) x) _ (planParticipantState_cases c.label x)
  | .benefitTransaction x => ByText.fromRule .benefitTransaction
      (ReturnsAndCollectionLaw.resolve (benefitTransactionRule c.label) x) _ (benefitTransaction_cases c.label x)
  | .ownershipReturn x => ByText.fromRule .ownershipReturn
      (ReturnsAndCollectionLaw.resolve (ownershipReturnRule c.label) x) _ (ownershipReturn_cases c.label x)
  | .localWithholding x => ByText.fromRule .localWithholding
      (ReturnsAndCollectionLaw.resolve (localWithholdingRule c.label) x) _ (localWithholding_cases c.label x)
  | .workingCredits x => ByText.fromRule .workingCredits
      (ReturnsAndCollectionLaw.resolve (workingCreditsRule c.label) x) _ (workingCredits_cases c.label x)
  | .publicGifts x => ByText.fromRule .publicGifts
      (ReturnsAndCollectionLaw.resolve (publicGiftsRule c.label) x) _ (publicGifts_cases c.label x)
  | .ownerAMT x => ByText.fromRule .ownerAMT
      (ReturnsAndCollectionLaw.resolve (ownerAMTRule c.label) x) _ (ownerAMT_cases c.label x)
  | .itemizerCap x => ByText.fromRule .itemizerCap
      (ReturnsAndCollectionLaw.resolve (itemizerCapRule c.label) x) _ (itemizerCap_cases c.label x)
  | .donationRules x => ByText.fromRule .donationRules
      (ReturnsAndCollectionLaw.resolve (donationRulesRule c.label) x) _ (donationRules_cases c.label x)
  | .minimumLedger x => ByText.fromRule .minimumLedger
      (ReturnsAndCollectionLaw.resolve (minimumLedgerRule c.label) x) _ (minimumLedger_cases c.label x)
  | .bookMinimum x => ByText.fromRule .bookMinimum
      (ReturnsAndCollectionLaw.resolve (bookMinimumRule c.label) x) _ (bookMinimum_cases c.label x)
  | .filingBase x => ByText.fromRule .filingBase
      (ReturnsAndCollectionLaw.resolve (filingBaseRule c.label) x) _ (filingBase_cases c.label x)
  | .taxableTransfers x => ByText.fromRule .taxableTransfers
      (ReturnsAndCollectionLaw.resolve (taxableTransfersRule c.label) x) _ (taxableTransfers_cases c.label x)
  | .disasterLedger x => ByText.fromRule .disasterLedger
      (ReturnsAndCollectionLaw.resolve (disasterLedgerRule c.label) x) _ (disasterLedger_cases c.label x)
  | .insurancePayments x => ByText.fromRule .insurancePayments
      (ReturnsAndCollectionLaw.resolve (insurancePaymentsRule c.label) x) _ (insurancePayments_cases c.label x)
  | .settlementRoles x => ByText.fromRule .settlementRoles
      (ReturnsAndCollectionLaw.resolve (settlementRolesRule c.label) x) _ (settlementRoles_cases c.label x)
  | .employerBenefits x => ByText.fromRule .employerBenefits
      (ReturnsAndCollectionLaw.resolve (employerBenefitsRule c.label) x) _ (employerBenefits_cases c.label x)
  | .otherBenefits x => ByText.fromRule .otherBenefits
      (ReturnsAndCollectionLaw.resolve (otherBenefitsRule c.label) x) _ (otherBenefits_cases c.label x)
  | .dischargeLedgers x => ByText.fromRule .dischargeLedgers
      (ReturnsAndCollectionLaw.resolve (dischargeLedgersRule c.label) x) _ (dischargeLedgers_cases c.label x)
  | .deductionsByOutlay x => ByText.fromRule .deductionsByOutlay
      (ReturnsAndCollectionLaw.resolve (deductionsByOutlayRule c.label) x) _ (deductionsByOutlay_cases c.label x)
  | .yearlyInterest x => ByText.fromRule .yearlyInterest
      (ReturnsAndCollectionLaw.resolve (yearlyInterestRule c.label) x) _ (yearlyInterest_cases c.label x)
  | .statutoryRecovery x => ByText.fromRule .statutoryRecovery
      (ReturnsAndCollectionLaw.resolve (statutoryRecoveryRule c.label) x) _ (statutoryRecovery_cases c.label x)
  | .electedRecovery x => ByText.fromRule .electedRecovery
      (ReturnsAndCollectionLaw.resolve (electedRecoveryRule c.label) x) _ (electedRecovery_cases c.label x)
  | .netOperatingByYear x => ByText.fromRule .netOperatingByYear
      (ReturnsAndCollectionLaw.resolve (netOperatingByYearRule c.label) x) _ (netOperatingByYear_cases c.label x)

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
end TaxLaw.IncomeDeductionsYearsAndMethodsLaw
