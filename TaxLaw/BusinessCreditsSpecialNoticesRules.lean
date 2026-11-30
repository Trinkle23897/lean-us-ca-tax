import TaxLaw.AfterPropertySeizure
import TaxLaw.BenefitAndHealthStatements
import TaxLaw.BusinessCreditsSpecialNoticesTexts
import TaxLaw.CapitalChangeStatements
import TaxLaw.CollectionHearingsAndLimits
import TaxLaw.DemandAndPaymentPlans
import TaxLaw.ForeignInterestsFiled
import TaxLaw.InitialCollectionAndDeposits
import TaxLaw.NotifiedDeficiencies
import TaxLaw.OutsidePayeeReports
import TaxLaw.PastRecoveryAwards
import TaxLaw.PremiumAndSavingsAwards
import TaxLaw.PriorClaimsAndDischarges
import TaxLaw.RefundApplicationsOrdered
import TaxLaw.RefundsOfPassedOnExcise
import TaxLaw.ReturnAccessControls
import TaxLaw.ReturnAddressesAndNotices
import TaxLaw.StatusAndGiftNotices
namespace TaxLaw.BusinessCreditsSpecialNoticesLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | specialNotices (facts : SpecialNoticesQuestion)
  | eventNotifications (facts : EventNotificationsQuestion)
  | employerFilings (facts : EmployerFilingsQuestion)
  | foreignDocuments (facts : ForeignDocumentsQuestion)
  | familyDisclosures (facts : FamilyDisclosuresQuestion)
  | basisAndClosing (facts : BasisAndClosingQuestion)
  | addressesAndNotices (facts : AddressesAndNoticesQuestion)
  | accessToPublicFiles (facts : AccessToPublicFilesQuestion)
  | disclosurePolicy (facts : ReturnDisclosureInquiry)
  | paymentExtensions (facts : PaymentExtensionsQuestion)
  | familyEstatePayment (facts : FamilyEstatePaymentQuestion)
  | initialCollection (facts : InitialCollectionQuestion)
  | noticeAndCourt (facts : NoticeAndCourtQuestion)
  | incomeAndLevies (facts : IncomeAndLeviesQuestion)
  | lienPriorities (facts : LienPrioritiesQuestion)
  | seizureAndRelease (facts : SeizureAndReleaseQuestion)
  | consumerRefunds (facts : ConsumerRefundsQuestion)
  | refundRouting (facts : RefundRoutingQuestion)
  | recoveryFamily (facts : RecoveryFamilyQuestion)
  | periodAwards (facts : PeriodAwardsQuestion)
  | specialNoticesCalc (facts : SpecialNoticesQuestion)
  | eventNotificationsCalc (facts : EventNotificationsQuestion)
  | employerFilingsCalc (facts : EmployerFilingsQuestion)
  | foreignDocumentsCalc (facts : ForeignDocumentsQuestion)
  | familyDisclosuresCalc (facts : FamilyDisclosuresQuestion)
  | basisAndClosingCalc (facts : BasisAndClosingQuestion)
  | addressesAndNoticesCalc (facts : AddressesAndNoticesQuestion)
  | accessToPublicFilesCalc (facts : AccessToPublicFilesQuestion)
  | disclosurePolicyCalc (facts : ReturnAccess)
  | paymentExtensionsCalc (facts : PaymentExtensionsQuestion)
  | familyEstatePaymentCalc (facts : EstateInstallments)
  | initialCollectionCalc (facts : InitialCollectionQuestion)
  | noticeAndCourtCalc (facts : NoticeAndCourtQuestion)
  | incomeAndLeviesCalc (facts : IncomeAndLeviesQuestion)
  | lienPrioritiesCalc (facts : LienPrioritiesQuestion)
  | seizureAndReleaseCalc (facts : SeizureAndReleaseQuestion)
  | consumerRefundsCalc (facts : ConsumerRefundsQuestion)
  | refundRoutingCalc (facts : RefundRoutingQuestion)
  | recoveryFamilyCalc (facts : RecoveryFamilyQuestion)
  | periodAwardsCalc (facts : PeriodAwardsQuestion)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | specialNotices (v : Judgments TradeEffect)
  | eventNotifications (v : Judgments TradeEffect)
  | employerFilings (v : Judgments TradeEffect)
  | foreignDocuments (v : Judgments TradeEffect)
  | familyDisclosures (v : Judgments TradeEffect)
  | basisAndClosing (v : Judgments TradeEffect)
  | addressesAndNotices (v : Judgments TradeEffect)
  | accessToPublicFiles (v : Judgments TradeEffect)
  | disclosurePolicy (v : Judgments TradeEffect)
  | paymentExtensions (v : Judgments TradeEffect)
  | familyEstatePayment (v : Judgments TradeEffect)
  | initialCollection (v : Judgments TradeEffect)
  | noticeAndCourt (v : Judgments TradeEffect)
  | incomeAndLevies (v : Judgments TradeEffect)
  | lienPriorities (v : Judgments TradeEffect)
  | seizureAndRelease (v : Judgments TradeEffect)
  | consumerRefunds (v : Judgments TradeEffect)
  | refundRouting (v : Judgments TradeEffect)
  | recoveryFamily (v : Judgments TradeEffect)
  | periodAwards (v : Judgments TradeEffect)
  | specialNoticesCalc (v : LetterEffect)
  | eventNotificationsCalc (v : EventObligation)
  | employerFilingsCalc (v : WorkNotice)
  | foreignDocumentsCalc (v : ForeignCompanyResult)
  | familyDisclosuresCalc (v : FamilyDisclosure)
  | basisAndClosingCalc (v : SaleReporting)
  | addressesAndNoticesCalc (v : AdministrativeNotice)
  | accessToPublicFilesCalc (v : PublicAccess)
  | disclosurePolicyCalc (v : ReturnAccessEffect)
  | paymentExtensionsCalc (v : RequiredPayment)
  | familyEstatePaymentCalc (v : InstallmentEstateResult)
  | initialCollectionCalc (v : CollectionOutcome)
  | noticeAndCourtCalc (v : DeficiencyResult)
  | incomeAndLeviesCalc (v : LevyRightsAndLimits)
  | lienPrioritiesCalc (v : LienResult)
  | seizureAndReleaseCalc (v : SeizedProceeds)
  | consumerRefundsCalc (v : ExciseAllowance)
  | refundRoutingCalc (v : AdministrativeRefund)
  | recoveryFamilyCalc (v : RecoveryAward)
  | periodAwardsCalc (v : DatedGrantAnswer)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .specialNotices x => ByText.fromRule .specialNotices
      (ReturnsAndCollectionLaw.resolve (specialNoticesRule c.label) x) _ (specialNotices_cases c.label x)
  | .eventNotifications x => ByText.fromRule .eventNotifications
      (ReturnsAndCollectionLaw.resolve (eventNotificationsRule c.label) x) _ (eventNotifications_cases c.label x)
  | .employerFilings x => ByText.fromRule .employerFilings
      (ReturnsAndCollectionLaw.resolve (employerFilingsRule c.label) x) _ (employerFilings_cases c.label x)
  | .foreignDocuments x => ByText.fromRule .foreignDocuments
      (ReturnsAndCollectionLaw.resolve (foreignDocumentsRule c.label) x) _ (foreignDocuments_cases c.label x)
  | .familyDisclosures x => ByText.fromRule .familyDisclosures
      (ReturnsAndCollectionLaw.resolve (familyDisclosuresRule c.label) x) _ (familyDisclosures_cases c.label x)
  | .basisAndClosing x => ByText.fromRule .basisAndClosing
      (ReturnsAndCollectionLaw.resolve (basisAndClosingRule c.label) x) _ (basisAndClosing_cases c.label x)
  | .addressesAndNotices x => ByText.fromRule .addressesAndNotices
      (ReturnsAndCollectionLaw.resolve (addressesAndNoticesRule c.label) x) _ (addressesAndNotices_cases c.label x)
  | .accessToPublicFiles x => ByText.fromRule .accessToPublicFiles
      (ReturnsAndCollectionLaw.resolve (accessToPublicFilesRule c.label) x) _ (accessToPublicFiles_cases c.label x)
  | .disclosurePolicy x => ByText.fromRule .disclosurePolicy
      (ReturnsAndCollectionLaw.resolve (disclosurePolicyRule c.label) x) _ (disclosurePolicy_cases c.label x)
  | .paymentExtensions x => ByText.fromRule .paymentExtensions
      (ReturnsAndCollectionLaw.resolve (paymentExtensionsRule c.label) x) _ (paymentExtensions_cases c.label x)
  | .familyEstatePayment x => ByText.fromRule .familyEstatePayment
      (ReturnsAndCollectionLaw.resolve (familyEstatePaymentRule c.label) x) _ (familyEstatePayment_cases c.label x)
  | .initialCollection x => ByText.fromRule .initialCollection
      (ReturnsAndCollectionLaw.resolve (initialCollectionRule c.label) x) _ (initialCollection_cases c.label x)
  | .noticeAndCourt x => ByText.fromRule .noticeAndCourt
      (ReturnsAndCollectionLaw.resolve (noticeAndCourtRule c.label) x) _ (noticeAndCourt_cases c.label x)
  | .incomeAndLevies x => ByText.fromRule .incomeAndLevies
      (ReturnsAndCollectionLaw.resolve (incomeAndLeviesRule c.label) x) _ (incomeAndLevies_cases c.label x)
  | .lienPriorities x => ByText.fromRule .lienPriorities
      (ReturnsAndCollectionLaw.resolve (lienPrioritiesRule c.label) x) _ (lienPriorities_cases c.label x)
  | .seizureAndRelease x => ByText.fromRule .seizureAndRelease
      (ReturnsAndCollectionLaw.resolve (seizureAndReleaseRule c.label) x) _ (seizureAndRelease_cases c.label x)
  | .consumerRefunds x => ByText.fromRule .consumerRefunds
      (ReturnsAndCollectionLaw.resolve (consumerRefundsRule c.label) x) _ (consumerRefunds_cases c.label x)
  | .refundRouting x => ByText.fromRule .refundRouting
      (ReturnsAndCollectionLaw.resolve (refundRoutingRule c.label) x) _ (refundRouting_cases c.label x)
  | .recoveryFamily x => ByText.fromRule .recoveryFamily
      (ReturnsAndCollectionLaw.resolve (recoveryFamilyRule c.label) x) _ (recoveryFamily_cases c.label x)
  | .periodAwards x => ByText.fromRule .periodAwards
      (ReturnsAndCollectionLaw.resolve (periodAwardsRule c.label) x) _ (periodAwards_cases c.label x)
  | .specialNoticesCalc x => ByText.fromRule .specialNoticesCalc
      (ReturnsAndCollectionLaw.resolve (specialNoticesCalcRule c.label) x) _ (specialNoticesCalc_exact c.label x)
  | .eventNotificationsCalc x => ByText.fromRule .eventNotificationsCalc
      (ReturnsAndCollectionLaw.resolve (eventNotificationsCalcRule c.label) x) _ (eventNotificationsCalc_exact c.label x)
  | .employerFilingsCalc x => ByText.fromRule .employerFilingsCalc
      (ReturnsAndCollectionLaw.resolve (employerFilingsCalcRule c.label) x) _ (employerFilingsCalc_exact c.label x)
  | .foreignDocumentsCalc x => ByText.fromRule .foreignDocumentsCalc
      (ReturnsAndCollectionLaw.resolve (foreignDocumentsCalcRule c.label) x) _ (foreignDocumentsCalc_exact c.label x)
  | .familyDisclosuresCalc x => ByText.fromRule .familyDisclosuresCalc
      (ReturnsAndCollectionLaw.resolve (familyDisclosuresCalcRule c.label) x) _ (familyDisclosuresCalc_exact c.label x)
  | .basisAndClosingCalc x => ByText.fromRule .basisAndClosingCalc
      (ReturnsAndCollectionLaw.resolve (basisAndClosingCalcRule c.label) x) _ (basisAndClosingCalc_exact c.label x)
  | .addressesAndNoticesCalc x => ByText.fromRule .addressesAndNoticesCalc
      (ReturnsAndCollectionLaw.resolve (addressesAndNoticesCalcRule c.label) x) _ (addressesAndNoticesCalc_exact c.label x)
  | .accessToPublicFilesCalc x => ByText.fromRule .accessToPublicFilesCalc
      (ReturnsAndCollectionLaw.resolve (accessToPublicFilesCalcRule c.label) x) _ (accessToPublicFilesCalc_exact c.label x)
  | .disclosurePolicyCalc x => ByText.fromRule .disclosurePolicyCalc
      (ReturnsAndCollectionLaw.resolve (disclosurePolicyCalcRule c.label) x) _ (disclosurePolicyCalc_exact c.label x)
  | .paymentExtensionsCalc x => ByText.fromRule .paymentExtensionsCalc
      (ReturnsAndCollectionLaw.resolve (paymentExtensionsCalcRule c.label) x) _ (paymentExtensionsCalc_exact c.label x)
  | .familyEstatePaymentCalc x => ByText.fromRule .familyEstatePaymentCalc
      (ReturnsAndCollectionLaw.resolve (familyEstatePaymentCalcRule c.label) x) _ (familyEstatePaymentCalc_exact c.label x)
  | .initialCollectionCalc x => ByText.fromRule .initialCollectionCalc
      (ReturnsAndCollectionLaw.resolve (initialCollectionCalcRule c.label) x) _ (initialCollectionCalc_exact c.label x)
  | .noticeAndCourtCalc x => ByText.fromRule .noticeAndCourtCalc
      (ReturnsAndCollectionLaw.resolve (noticeAndCourtCalcRule c.label) x) _ (noticeAndCourtCalc_exact c.label x)
  | .incomeAndLeviesCalc x => ByText.fromRule .incomeAndLeviesCalc
      (ReturnsAndCollectionLaw.resolve (incomeAndLeviesCalcRule c.label) x) _ (incomeAndLeviesCalc_exact c.label x)
  | .lienPrioritiesCalc x => ByText.fromRule .lienPrioritiesCalc
      (ReturnsAndCollectionLaw.resolve (lienPrioritiesCalcRule c.label) x) _ (lienPrioritiesCalc_exact c.label x)
  | .seizureAndReleaseCalc x => ByText.fromRule .seizureAndReleaseCalc
      (ReturnsAndCollectionLaw.resolve (seizureAndReleaseCalcRule c.label) x) _ (seizureAndReleaseCalc_exact c.label x)
  | .consumerRefundsCalc x => ByText.fromRule .consumerRefundsCalc
      (ReturnsAndCollectionLaw.resolve (consumerRefundsCalcRule c.label) x) _ (consumerRefundsCalc_exact c.label x)
  | .refundRoutingCalc x => ByText.fromRule .refundRoutingCalc
      (ReturnsAndCollectionLaw.resolve (refundRoutingCalcRule c.label) x) _ (refundRoutingCalc_exact c.label x)
  | .recoveryFamilyCalc x => ByText.fromRule .recoveryFamilyCalc
      (ReturnsAndCollectionLaw.resolve (recoveryFamilyCalcRule c.label) x) _ (recoveryFamilyCalc_exact c.label x)
  | .periodAwardsCalc x => ByText.fromRule .periodAwardsCalc
      (ReturnsAndCollectionLaw.resolve (periodAwardsCalcRule c.label) x) _ (periodAwardsCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsSpecialNoticesLaw
