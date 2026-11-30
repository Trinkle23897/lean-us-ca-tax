import TaxLaw.AdministrativeSettlements
import TaxLaw.ContestingIncomeRefunds
import TaxLaw.DistributionOfIncomeRefunds
import TaxLaw.IncomeRefundLimitationPeriods
import TaxLaw.JeopardyAndWeeklyFuel
import TaxLaw.OffersToCompromiseTax
import TaxLaw.StateProcedureUrgentHearingTexts
namespace TaxLaw.StateProcedureUrgentHearingLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | urgentHearing (facts : UrgentHearingQuestion)
  | weeklyFuel (facts : WeeklyFuelQuestion)
  | civilSettlements (facts : CivilSettlementsQuestion)
  | closingWithFTB (facts : ClosingWithFTBQuestion)
  | compromisedLiabilities (facts : CompromisedLiabilitiesQuestion)
  | administrativeIncomeRefund (facts : AdministrativeIncomeRefundQuestion)
  | incomeAppealPapers (facts : IncomeAppealPapersQuestion)
  | incomeRefundLitigation (facts : IncomeRefundLitigationQuestion)
  | franchiseRefundComplaint (facts : FranchiseRefundComplaintQuestion)
  | residencyChallenge (facts : ResidencyChallengeQuestion)
  | balanceOfFranchiseRefund (facts : BalanceOfFranchiseRefundQuestion)
  | directDepositDuties (facts : DirectDepositDutiesQuestion)
  | stateIncomePrepayments (facts : StateIncomePrepaymentsQuestion)
  | earlyIncomeEvent (facts : EarlyIncomeEventQuestion)
  | refundOfIncomeAdvance (facts : RefundOfIncomeAdvanceQuestion)
  | sCompanyTransfers (facts : SCompanyTransfersQuestion)
  | invalidBenefitOrFee (facts : InvalidBenefitOrFeeQuestion)
  | ordinaryFranchisePeriods (facts : OrdinaryFranchisePeriodsQuestion)
  | waiverAndClaimPeriods (facts : WaiverAndClaimPeriodsQuestion)
  | registeredPartnershipTimes (facts : RegisteredPartnershipTimesQuestion)
  | worthlessItemAndInterest (facts : WorthlessItemAndInterestQuestion)
  | interstateRefundClock (facts : InterstateRefundClockQuestion)
  | incomeItemShifts (facts : IncomeItemShiftsQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | urgentHearing (v : Judgments Effect)
  | weeklyFuel (v : Judgments Effect)
  | civilSettlements (v : Judgments Effect)
  | closingWithFTB (v : Judgments Effect)
  | compromisedLiabilities (v : Judgments Effect)
  | administrativeIncomeRefund (v : Judgments Effect)
  | incomeAppealPapers (v : Judgments Effect)
  | incomeRefundLitigation (v : Judgments Effect)
  | franchiseRefundComplaint (v : Judgments Effect)
  | residencyChallenge (v : Judgments Effect)
  | balanceOfFranchiseRefund (v : Judgments Effect)
  | directDepositDuties (v : Judgments Effect)
  | stateIncomePrepayments (v : Judgments Effect)
  | earlyIncomeEvent (v : Judgments Effect)
  | refundOfIncomeAdvance (v : Judgments Effect)
  | sCompanyTransfers (v : Judgments Effect)
  | invalidBenefitOrFee (v : Judgments Effect)
  | ordinaryFranchisePeriods (v : Judgments Effect)
  | waiverAndClaimPeriods (v : Judgments Effect)
  | registeredPartnershipTimes (v : Judgments Effect)
  | worthlessItemAndInterest (v : Judgments Effect)
  | interstateRefundClock (v : Judgments Effect)
  | incomeItemShifts (v : Judgments Effect)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .urgentHearing x => ByText.fromRule .urgentHearing
      (ReturnsAndCollectionLaw.resolve (urgentHearingRule c.label) x) _ (urgentHearing_cases c.label x)
  | .weeklyFuel x => ByText.fromRule .weeklyFuel
      (ReturnsAndCollectionLaw.resolve (weeklyFuelRule c.label) x) _ (weeklyFuel_cases c.label x)
  | .civilSettlements x => ByText.fromRule .civilSettlements
      (ReturnsAndCollectionLaw.resolve (civilSettlementsRule c.label) x) _ (civilSettlements_cases c.label x)
  | .closingWithFTB x => ByText.fromRule .closingWithFTB
      (ReturnsAndCollectionLaw.resolve (closingWithFTBRule c.label) x) _ (closingWithFTB_cases c.label x)
  | .compromisedLiabilities x => ByText.fromRule .compromisedLiabilities
      (ReturnsAndCollectionLaw.resolve (compromisedLiabilitiesRule c.label) x) _ (compromisedLiabilities_cases c.label x)
  | .administrativeIncomeRefund x => ByText.fromRule .administrativeIncomeRefund
      (ReturnsAndCollectionLaw.resolve (administrativeIncomeRefundRule c.label) x) _ (administrativeIncomeRefund_cases c.label x)
  | .incomeAppealPapers x => ByText.fromRule .incomeAppealPapers
      (ReturnsAndCollectionLaw.resolve (incomeAppealPapersRule c.label) x) _ (incomeAppealPapers_cases c.label x)
  | .incomeRefundLitigation x => ByText.fromRule .incomeRefundLitigation
      (ReturnsAndCollectionLaw.resolve (incomeRefundLitigationRule c.label) x) _ (incomeRefundLitigation_cases c.label x)
  | .franchiseRefundComplaint x => ByText.fromRule .franchiseRefundComplaint
      (ReturnsAndCollectionLaw.resolve (franchiseRefundComplaintRule c.label) x) _ (franchiseRefundComplaint_cases c.label x)
  | .residencyChallenge x => ByText.fromRule .residencyChallenge
      (ReturnsAndCollectionLaw.resolve (residencyChallengeRule c.label) x) _ (residencyChallenge_cases c.label x)
  | .balanceOfFranchiseRefund x => ByText.fromRule .balanceOfFranchiseRefund
      (ReturnsAndCollectionLaw.resolve (balanceOfFranchiseRefundRule c.label) x) _ (balanceOfFranchiseRefund_cases c.label x)
  | .directDepositDuties x => ByText.fromRule .directDepositDuties
      (ReturnsAndCollectionLaw.resolve (directDepositDutiesRule c.label) x) _ (directDepositDuties_cases c.label x)
  | .stateIncomePrepayments x => ByText.fromRule .stateIncomePrepayments
      (ReturnsAndCollectionLaw.resolve (stateIncomePrepaymentsRule c.label) x) _ (stateIncomePrepayments_cases c.label x)
  | .earlyIncomeEvent x => ByText.fromRule .earlyIncomeEvent
      (ReturnsAndCollectionLaw.resolve (earlyIncomeEventRule c.label) x) _ (earlyIncomeEvent_cases c.label x)
  | .refundOfIncomeAdvance x => ByText.fromRule .refundOfIncomeAdvance
      (ReturnsAndCollectionLaw.resolve (refundOfIncomeAdvanceRule c.label) x) _ (refundOfIncomeAdvance_cases c.label x)
  | .sCompanyTransfers x => ByText.fromRule .sCompanyTransfers
      (ReturnsAndCollectionLaw.resolve (sCompanyTransfersRule c.label) x) _ (sCompanyTransfers_cases c.label x)
  | .invalidBenefitOrFee x => ByText.fromRule .invalidBenefitOrFee
      (ReturnsAndCollectionLaw.resolve (invalidBenefitOrFeeRule c.label) x) _ (invalidBenefitOrFee_cases c.label x)
  | .ordinaryFranchisePeriods x => ByText.fromRule .ordinaryFranchisePeriods
      (ReturnsAndCollectionLaw.resolve (ordinaryFranchisePeriodsRule c.label) x) _ (ordinaryFranchisePeriods_cases c.label x)
  | .waiverAndClaimPeriods x => ByText.fromRule .waiverAndClaimPeriods
      (ReturnsAndCollectionLaw.resolve (waiverAndClaimPeriodsRule c.label) x) _ (waiverAndClaimPeriods_cases c.label x)
  | .registeredPartnershipTimes x => ByText.fromRule .registeredPartnershipTimes
      (ReturnsAndCollectionLaw.resolve (registeredPartnershipTimesRule c.label) x) _ (registeredPartnershipTimes_cases c.label x)
  | .worthlessItemAndInterest x => ByText.fromRule .worthlessItemAndInterest
      (ReturnsAndCollectionLaw.resolve (worthlessItemAndInterestRule c.label) x) _ (worthlessItemAndInterest_cases c.label x)
  | .interstateRefundClock x => ByText.fromRule .interstateRefundClock
      (ReturnsAndCollectionLaw.resolve (interstateRefundClockRule c.label) x) _ (interstateRefundClock_cases c.label x)
  | .incomeItemShifts x => ByText.fromRule .incomeItemShifts
      (ReturnsAndCollectionLaw.resolve (incomeItemShiftsRule c.label) x) _ (incomeItemShifts_cases c.label x)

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
end TaxLaw.StateProcedureUrgentHearingLaw
