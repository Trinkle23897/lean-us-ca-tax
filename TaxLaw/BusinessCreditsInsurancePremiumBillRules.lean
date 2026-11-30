import TaxLaw.BusinessCreditsInsurancePremiumBillTexts
import TaxLaw.FormerCaliforniaTransferTaxes
import TaxLaw.FuelMoneyAccounts
import TaxLaw.InsuranceProceedings
import TaxLaw.TransportationBallotTax
namespace TaxLaw.BusinessCreditsInsurancePremiumBillLaw
open Lean
open TaxLaw.BusinessCreditsLaw
open CodeConstructionLaw (Judgments)
set_option maxHeartbeats 6000000

inductive Question where
  | insurancePremiumBill (facts : InsurancePremiumBillQuestion)
  | insuranceProceeding (facts : InsuranceProceedingQuestion)
  | formerEstateClaims (facts : FormerEstateClaimsQuestion)
  | fuelRefundUses (facts : FuelRefundUsesQuestion)
  | fuelTransferAccounts (facts : FuelTransferAccountsQuestion)
  | regionalTransitBallot (facts : RegionalTransitBallotQuestion)
  | insurancePremiumBillCalc (facts : PremiumInsurerInputs)
  | insuranceProceedingCalc (facts : InsurerRequests)
  | formerEstateClaimsCalc (facts : LegacyTransferFacts)
  | fuelRefundUsesCalc (facts : PumpClaimFacts)
  | fuelTransferAccountsCalc (facts : FuelFundPeriod)
  | regionalTransitBallotCalc (facts : TransportElection)
  deriving Repr, ToJson, FromJson

inductive Reply where
  | insurancePremiumBill (v : Judgments TradeEffect)
  | insuranceProceeding (v : Judgments TradeEffect)
  | formerEstateClaims (v : Judgments TradeEffect)
  | fuelRefundUses (v : Judgments TradeEffect)
  | fuelTransferAccounts (v : Judgments TradeEffect)
  | regionalTransitBallot (v : Judgments TradeEffect)
  | insurancePremiumBillCalc (v : PremiumInsurerBooks)
  | insuranceProceedingCalc (v : CarrierProceedings)
  | formerEstateClaimsCalc (v : CaliforniaTransferAccount)
  | fuelRefundUsesCalc (v : PumpCredits)
  | fuelTransferAccountsCalc (v : FuelFundOrder)
  | regionalTransitBallotCalc (v : TransportProceeds)
  deriving Repr, ToJson, DecidableEq

def findRule (c : Code) : Question → ByText.Deduction Reply
  | .insurancePremiumBill x => ByText.fromRule .insurancePremiumBill
      (ReturnsAndCollectionLaw.resolve (insurancePremiumBillRule c.label) x) _ (insurancePremiumBill_cases c.label x)
  | .insuranceProceeding x => ByText.fromRule .insuranceProceeding
      (ReturnsAndCollectionLaw.resolve (insuranceProceedingRule c.label) x) _ (insuranceProceeding_cases c.label x)
  | .formerEstateClaims x => ByText.fromRule .formerEstateClaims
      (ReturnsAndCollectionLaw.resolve (formerEstateClaimsRule c.label) x) _ (formerEstateClaims_cases c.label x)
  | .fuelRefundUses x => ByText.fromRule .fuelRefundUses
      (ReturnsAndCollectionLaw.resolve (fuelRefundUsesRule c.label) x) _ (fuelRefundUses_cases c.label x)
  | .fuelTransferAccounts x => ByText.fromRule .fuelTransferAccounts
      (ReturnsAndCollectionLaw.resolve (fuelTransferAccountsRule c.label) x) _ (fuelTransferAccounts_cases c.label x)
  | .regionalTransitBallot x => ByText.fromRule .regionalTransitBallot
      (ReturnsAndCollectionLaw.resolve (regionalTransitBallotRule c.label) x) _ (regionalTransitBallot_cases c.label x)
  | .insurancePremiumBillCalc x => ByText.fromRule .insurancePremiumBillCalc
      (ReturnsAndCollectionLaw.resolve (insurancePremiumBillCalcRule c.label) x) _ (insurancePremiumBillCalc_exact c.label x)
  | .insuranceProceedingCalc x => ByText.fromRule .insuranceProceedingCalc
      (ReturnsAndCollectionLaw.resolve (insuranceProceedingCalcRule c.label) x) _ (insuranceProceedingCalc_exact c.label x)
  | .formerEstateClaimsCalc x => ByText.fromRule .formerEstateClaimsCalc
      (ReturnsAndCollectionLaw.resolve (formerEstateClaimsCalcRule c.label) x) _ (formerEstateClaimsCalc_exact c.label x)
  | .fuelRefundUsesCalc x => ByText.fromRule .fuelRefundUsesCalc
      (ReturnsAndCollectionLaw.resolve (fuelRefundUsesCalcRule c.label) x) _ (fuelRefundUsesCalc_exact c.label x)
  | .fuelTransferAccountsCalc x => ByText.fromRule .fuelTransferAccountsCalc
      (ReturnsAndCollectionLaw.resolve (fuelTransferAccountsCalcRule c.label) x) _ (fuelTransferAccountsCalc_exact c.label x)
  | .regionalTransitBallotCalc x => ByText.fromRule .regionalTransitBallotCalc
      (ReturnsAndCollectionLaw.resolve (regionalTransitBallotCalcRule c.label) x) _ (regionalTransitBallotCalc_exact c.label x)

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
end TaxLaw.BusinessCreditsInsurancePremiumBillLaw
