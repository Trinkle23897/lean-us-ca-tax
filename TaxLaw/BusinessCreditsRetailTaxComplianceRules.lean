import TaxLaw.BusinessCreditsRetailTaxComplianceTexts
import TaxLaw.LocalPhoneOrdinances
import TaxLaw.MineralAndOilAccounts
import TaxLaw.RegulatedRetailFunds
import TaxLaw.RetailRevenueCompliance
import TaxLaw.TelephoneRateDecisions
import TaxLaw.TimberAndPowerAccounts
import TaxLaw.WasteAndRegulatoryFunds
namespace TaxLaw.BusinessCreditsRetailTaxComplianceLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | retailTaxCompliance (facts : RetailTaxComplianceQuestion)
  | retailFinance (facts : RetailFinanceQuestion)
  | timberPower (facts : TimberPowerQuestion)
  | mineralRemittances (facts : MineralRemittancesQuestion)
  | wasteReturns (facts : WasteReturnsQuestion)
  | phoneSubscriber (facts : PhoneSubscriberQuestion)
  | phonePlanning (facts : PhonePlanningQuestion)
  | mobileSales (facts : MobileSalesQuestion)
  | mobileOrdinances (facts : MobileOrdinancesQuestion)
  | retailTaxComplianceCalc (facts : RetailRemittanceFacts)
  | retailFinanceCalc (facts : RegulatedTrustData)
  | timberPowerCalc (facts : TimberPowerData)
  | mineralRemittancesCalc (facts : MineralAndOilData)
  | wasteReturnsCalc (facts : CaliforniaLevyPeriod)
  | phoneSubscriberCalc (facts : ServiceBillingFacts)
  | phonePlanningCalc (facts : CommunicationBudget)
  | mobileSalesCalc (facts : PrepaidAccounts)
  | mobileOrdinancesCalc (facts : PrepaidOrdinanceData)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | retailTaxCompliance (v : Judgments TradeEffect)
  | retailFinance (v : Judgments TradeEffect)
  | timberPower (v : Judgments TradeEffect)
  | mineralRemittances (v : Judgments TradeEffect)
  | wasteReturns (v : Judgments TradeEffect)
  | phoneSubscriber (v : Judgments TradeEffect)
  | phonePlanning (v : Judgments TradeEffect)
  | mobileSales (v : Judgments TradeEffect)
  | mobileOrdinances (v : Judgments TradeEffect)
  | retailTaxComplianceCalc (v : RetailAssessments)
  | retailFinanceCalc (v : RegulatedTrustAllocations)
  | timberPowerCalc (v : TimberPowerStatement)
  | mineralRemittancesCalc (v : MineralAndOilTax)
  | wasteReturnsCalc (v : CaliforniaLevyFiling)
  | phoneSubscriberCalc (v : ServiceBillingStatement)
  | phonePlanningCalc (v : CommunicationsSpending)
  | mobileSalesCalc (v : PrepaidEarnings)
  | mobileOrdinancesCalc (v : PrepaidOrdinanceEffects)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .retailTaxCompliance x => ByText.fromRule .retailTaxCompliance
      (ReturnsAndCollectionLaw.resolve (retailTaxComplianceRule c.label) x) _ (retailTaxCompliance_cases c.label x)
  | .retailFinance x => ByText.fromRule .retailFinance
      (ReturnsAndCollectionLaw.resolve (retailFinanceRule c.label) x) _ (retailFinance_cases c.label x)
  | .timberPower x => ByText.fromRule .timberPower
      (ReturnsAndCollectionLaw.resolve (timberPowerRule c.label) x) _ (timberPower_cases c.label x)
  | .mineralRemittances x => ByText.fromRule .mineralRemittances
      (ReturnsAndCollectionLaw.resolve (mineralRemittancesRule c.label) x) _ (mineralRemittances_cases c.label x)
  | .wasteReturns x => ByText.fromRule .wasteReturns
      (ReturnsAndCollectionLaw.resolve (wasteReturnsRule c.label) x) _ (wasteReturns_cases c.label x)
  | .phoneSubscriber x => ByText.fromRule .phoneSubscriber
      (ReturnsAndCollectionLaw.resolve (phoneSubscriberRule c.label) x) _ (phoneSubscriber_cases c.label x)
  | .phonePlanning x => ByText.fromRule .phonePlanning
      (ReturnsAndCollectionLaw.resolve (phonePlanningRule c.label) x) _ (phonePlanning_cases c.label x)
  | .mobileSales x => ByText.fromRule .mobileSales
      (ReturnsAndCollectionLaw.resolve (mobileSalesRule c.label) x) _ (mobileSales_cases c.label x)
  | .mobileOrdinances x => ByText.fromRule .mobileOrdinances
      (ReturnsAndCollectionLaw.resolve (mobileOrdinancesRule c.label) x) _ (mobileOrdinances_cases c.label x)
  | .retailTaxComplianceCalc x => ByText.fromRule .retailTaxComplianceCalc
      (ReturnsAndCollectionLaw.resolve (retailTaxComplianceCalcRule c.label) x) _ (retailTaxComplianceCalc_exact c.label x)
  | .retailFinanceCalc x => ByText.fromRule .retailFinanceCalc
      (ReturnsAndCollectionLaw.resolve (retailFinanceCalcRule c.label) x) _ (retailFinanceCalc_exact c.label x)
  | .timberPowerCalc x => ByText.fromRule .timberPowerCalc
      (ReturnsAndCollectionLaw.resolve (timberPowerCalcRule c.label) x) _ (timberPowerCalc_exact c.label x)
  | .mineralRemittancesCalc x => ByText.fromRule .mineralRemittancesCalc
      (ReturnsAndCollectionLaw.resolve (mineralRemittancesCalcRule c.label) x) _ (mineralRemittancesCalc_exact c.label x)
  | .wasteReturnsCalc x => ByText.fromRule .wasteReturnsCalc
      (ReturnsAndCollectionLaw.resolve (wasteReturnsCalcRule c.label) x) _ (wasteReturnsCalc_exact c.label x)
  | .phoneSubscriberCalc x => ByText.fromRule .phoneSubscriberCalc
      (ReturnsAndCollectionLaw.resolve (phoneSubscriberCalcRule c.label) x) _ (phoneSubscriberCalc_exact c.label x)
  | .phonePlanningCalc x => ByText.fromRule .phonePlanningCalc
      (ReturnsAndCollectionLaw.resolve (phonePlanningCalcRule c.label) x) _ (phonePlanningCalc_exact c.label x)
  | .mobileSalesCalc x => ByText.fromRule .mobileSalesCalc
      (ReturnsAndCollectionLaw.resolve (mobileSalesCalcRule c.label) x) _ (mobileSalesCalc_exact c.label x)
  | .mobileOrdinancesCalc x => ByText.fromRule .mobileOrdinancesCalc
      (ReturnsAndCollectionLaw.resolve (mobileOrdinancesCalcRule c.label) x) _ (mobileOrdinancesCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsRetailTaxComplianceLaw
