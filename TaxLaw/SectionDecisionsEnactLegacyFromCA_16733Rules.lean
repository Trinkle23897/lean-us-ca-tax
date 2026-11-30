import TaxLaw.EnactLegacyFromCA_16733
import TaxLaw.EnactLevy
import TaxLaw.EnactLevyAuthority
import TaxLaw.EnactLicenseFees
import TaxLaw.EnactListed
import TaxLaw.EnactLocal
import TaxLaw.EnactLocalLevies
import TaxLaw.EnactLoss
import TaxLaw.EnactMachine
import TaxLaw.EnactMandated
import TaxLaw.EnactMarkets
import TaxLaw.EnactMedical
import TaxLaw.EnactMerchants
import TaxLaw.EnactMultistate
import TaxLaw.EnactMutual
import TaxLaw.EnactNonDomestic
import TaxLaw.EnactOverhead
import TaxLaw.EnactOwnerRedemption
import TaxLaw.EnactParcel
import TaxLaw.EnactParcelClaims
import TaxLaw.EnactParcelRefund
import TaxLaw.EnactPassive
import TaxLaw.EnactPatron
import TaxLaw.EnactPayroll
import TaxLaw.EnactPension
import TaxLaw.EnactPermits
import TaxLaw.EnactPersonalCredit
import TaxLaw.SectionDecisionsEnactLegacyFromCA_16733Texts
namespace TaxLaw.SectionDecisionsEnactLegacyFromCA_16733Law
open Lean
open TaxLaw.SectionDecisionsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | enactLegacyFromCA_16733 (facts : EnactLegacyFromCA_16733Input)
  | enactLevy (facts : EnactLevyInput)
  | enactLevyAuthority (facts : EnactLevyAuthorityInput)
  | enactLicenseFees (facts : EnactLicenseFeesInput)
  | enactListed (facts : EnactListedInput)
  | enactLocal (facts : EnactLocalInput)
  | enactLocalLevies (facts : EnactLocalLeviesInput)
  | enactLoss (facts : EnactLossInput)
  | enactMachine (facts : EnactMachineInput)
  | enactMandated (facts : EnactMandatedInput)
  | enactMarkets (facts : EnactMarketsInput)
  | enactMedical (facts : EnactMedicalInput)
  | enactMerchants (facts : EnactMerchantsInput)
  | enactMultistate (facts : EnactMultistateInput)
  | enactMutual (facts : EnactMutualInput)
  | enactNonDomestic (facts : EnactNonDomesticInput)
  | enactOverhead (facts : EnactOverheadInput)
  | enactOwnerRedemption (facts : EnactOwnerRedemptionInput)
  | enactParcel (facts : EnactParcelInput)
  | enactParcelClaims (facts : EnactParcelClaimsInput)
  | enactParcelRefund (facts : EnactParcelRefundInput)
  | enactPassive (facts : EnactPassiveInput)
  | enactPatron (facts : EnactPatronInput)
  | enactPayroll (facts : EnactPayrollInput)
  | enactPension (facts : EnactPensionInput)
  | enactPermits (facts : EnactPermitsInput)
  | enactPersonalCredit (facts : EnactPersonalCreditInput)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | enactLegacyFromCA_16733 (v : Judgments EnactLegacyFromCA_16733Value)
  | enactLevy (v : Judgments EnactLevyValue)
  | enactLevyAuthority (v : Judgments EnactLevyAuthorityValue)
  | enactLicenseFees (v : Judgments EnactLicenseFeesValue)
  | enactListed (v : Judgments EnactListedValue)
  | enactLocal (v : Judgments EnactLocalValue)
  | enactLocalLevies (v : Judgments EnactLocalLeviesValue)
  | enactLoss (v : Judgments EnactLossValue)
  | enactMachine (v : Judgments EnactMachineValue)
  | enactMandated (v : Judgments EnactMandatedValue)
  | enactMarkets (v : Judgments EnactMarketsValue)
  | enactMedical (v : Judgments EnactMedicalValue)
  | enactMerchants (v : Judgments EnactMerchantsValue)
  | enactMultistate (v : Judgments EnactMultistateValue)
  | enactMutual (v : Judgments EnactMutualValue)
  | enactNonDomestic (v : Judgments EnactNonDomesticValue)
  | enactOverhead (v : Judgments EnactOverheadValue)
  | enactOwnerRedemption (v : Judgments EnactOwnerRedemptionValue)
  | enactParcel (v : Judgments EnactParcelValue)
  | enactParcelClaims (v : Judgments EnactParcelClaimsValue)
  | enactParcelRefund (v : Judgments EnactParcelRefundValue)
  | enactPassive (v : Judgments EnactPassiveValue)
  | enactPatron (v : Judgments EnactPatronValue)
  | enactPayroll (v : Judgments EnactPayrollValue)
  | enactPension (v : Judgments EnactPensionValue)
  | enactPermits (v : Judgments EnactPermitsValue)
  | enactPersonalCredit (v : Judgments EnactPersonalCreditValue)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .enactLegacyFromCA_16733 x => ByText.fromRule .enactLegacyFromCA_16733
      (ReturnsAndCollectionLaw.resolve (enactLegacyFromCA_16733Rule c.label) x) _ (enactLegacyFromCA_16733_cases c.label x)
  | .enactLevy x => ByText.fromRule .enactLevy
      (ReturnsAndCollectionLaw.resolve (enactLevyRule c.label) x) _ (enactLevy_cases c.label x)
  | .enactLevyAuthority x => ByText.fromRule .enactLevyAuthority
      (ReturnsAndCollectionLaw.resolve (enactLevyAuthorityRule c.label) x) _ (enactLevyAuthority_cases c.label x)
  | .enactLicenseFees x => ByText.fromRule .enactLicenseFees
      (ReturnsAndCollectionLaw.resolve (enactLicenseFeesRule c.label) x) _ (enactLicenseFees_cases c.label x)
  | .enactListed x => ByText.fromRule .enactListed
      (ReturnsAndCollectionLaw.resolve (enactListedRule c.label) x) _ (enactListed_cases c.label x)
  | .enactLocal x => ByText.fromRule .enactLocal
      (ReturnsAndCollectionLaw.resolve (enactLocalRule c.label) x) _ (enactLocal_cases c.label x)
  | .enactLocalLevies x => ByText.fromRule .enactLocalLevies
      (ReturnsAndCollectionLaw.resolve (enactLocalLeviesRule c.label) x) _ (enactLocalLevies_cases c.label x)
  | .enactLoss x => ByText.fromRule .enactLoss
      (ReturnsAndCollectionLaw.resolve (enactLossRule c.label) x) _ (enactLoss_cases c.label x)
  | .enactMachine x => ByText.fromRule .enactMachine
      (ReturnsAndCollectionLaw.resolve (enactMachineRule c.label) x) _ (enactMachine_cases c.label x)
  | .enactMandated x => ByText.fromRule .enactMandated
      (ReturnsAndCollectionLaw.resolve (enactMandatedRule c.label) x) _ (enactMandated_cases c.label x)
  | .enactMarkets x => ByText.fromRule .enactMarkets
      (ReturnsAndCollectionLaw.resolve (enactMarketsRule c.label) x) _ (enactMarkets_cases c.label x)
  | .enactMedical x => ByText.fromRule .enactMedical
      (ReturnsAndCollectionLaw.resolve (enactMedicalRule c.label) x) _ (enactMedical_cases c.label x)
  | .enactMerchants x => ByText.fromRule .enactMerchants
      (ReturnsAndCollectionLaw.resolve (enactMerchantsRule c.label) x) _ (enactMerchants_cases c.label x)
  | .enactMultistate x => ByText.fromRule .enactMultistate
      (ReturnsAndCollectionLaw.resolve (enactMultistateRule c.label) x) _ (enactMultistate_cases c.label x)
  | .enactMutual x => ByText.fromRule .enactMutual
      (ReturnsAndCollectionLaw.resolve (enactMutualRule c.label) x) _ (enactMutual_cases c.label x)
  | .enactNonDomestic x => ByText.fromRule .enactNonDomestic
      (ReturnsAndCollectionLaw.resolve (enactNonDomesticRule c.label) x) _ (enactNonDomestic_cases c.label x)
  | .enactOverhead x => ByText.fromRule .enactOverhead
      (ReturnsAndCollectionLaw.resolve (enactOverheadRule c.label) x) _ (enactOverhead_cases c.label x)
  | .enactOwnerRedemption x => ByText.fromRule .enactOwnerRedemption
      (ReturnsAndCollectionLaw.resolve (enactOwnerRedemptionRule c.label) x) _ (enactOwnerRedemption_cases c.label x)
  | .enactParcel x => ByText.fromRule .enactParcel
      (ReturnsAndCollectionLaw.resolve (enactParcelRule c.label) x) _ (enactParcel_cases c.label x)
  | .enactParcelClaims x => ByText.fromRule .enactParcelClaims
      (ReturnsAndCollectionLaw.resolve (enactParcelClaimsRule c.label) x) _ (enactParcelClaims_cases c.label x)
  | .enactParcelRefund x => ByText.fromRule .enactParcelRefund
      (ReturnsAndCollectionLaw.resolve (enactParcelRefundRule c.label) x) _ (enactParcelRefund_cases c.label x)
  | .enactPassive x => ByText.fromRule .enactPassive
      (ReturnsAndCollectionLaw.resolve (enactPassiveRule c.label) x) _ (enactPassive_cases c.label x)
  | .enactPatron x => ByText.fromRule .enactPatron
      (ReturnsAndCollectionLaw.resolve (enactPatronRule c.label) x) _ (enactPatron_cases c.label x)
  | .enactPayroll x => ByText.fromRule .enactPayroll
      (ReturnsAndCollectionLaw.resolve (enactPayrollRule c.label) x) _ (enactPayroll_cases c.label x)
  | .enactPension x => ByText.fromRule .enactPension
      (ReturnsAndCollectionLaw.resolve (enactPensionRule c.label) x) _ (enactPension_cases c.label x)
  | .enactPermits x => ByText.fromRule .enactPermits
      (ReturnsAndCollectionLaw.resolve (enactPermitsRule c.label) x) _ (enactPermits_cases c.label x)
  | .enactPersonalCredit x => ByText.fromRule .enactPersonalCredit
      (ReturnsAndCollectionLaw.resolve (enactPersonalCreditRule c.label) x) _ (enactPersonalCredit_cases c.label x)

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
end TaxLaw.SectionDecisionsEnactLegacyFromCA_16733Law
