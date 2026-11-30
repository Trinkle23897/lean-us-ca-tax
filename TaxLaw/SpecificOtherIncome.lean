import TaxLaw.SingleArticleOutcomes
import TaxLaw.Affiliated
import TaxLaw.AgentLiability
import TaxLaw.BankReserves
import TaxLaw.BusinessConnection
import TaxLaw.ChangeConsent
import TaxLaw.Depletion
import TaxLaw.ForeignInclusions
import TaxLaw.Generations
import TaxLaw.GrossIncome
import TaxLaw.ListedIncome
import TaxLaw.MeasuredEarnings
import TaxLaw.PartnerAssets
import TaxLaw.PartnerExit
import TaxLaw.SaleOfPartnership
import TaxLaw.TransitAndTransfer
import TaxLaw.TrustPowers
import TaxLaw.Wealth

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificOtherIncomeTest where
  | byUS_442 («facts» : TaxLaw.AccountingYear.Proposal)
  | byUS_64 («facts» : TaxLaw.Definitions.Trade)
  | byUS_65 («facts» : TaxLaw.Definitions.Trade)
  | byUS_1501 («facts» : TaxLaw.Elections.Group)
  | byUS_612 («facts» : TaxLaw.Extraction.Deposit)
  | byUS_581 («facts» : TaxLaw.Financial.Charter)
  | byUS_722 («facts» : TaxLaw.FirmPartner.Deposit)
  | byUS_723 («facts» : TaxLaw.FirmPartner.Deposit)
  | byUS_741 («facts» : TaxLaw.FirmPartner.Sale)
  | byUS_742 («facts» : TaxLaw.FirmPartner.Acquisition)
  | byUS_753 («facts» : TaxLaw.FirmPartner.Retiring)
  | byUS_2002 («facts» : TaxLaw.GST.Executor)
  | byUS_2203 («facts» : TaxLaw.GST.Executor)
  | byUS_878 («foreignEducationalCharitableOrExempt» : Bool)
  | byUS_78 («facts» : TaxLaw.Listed.Deemed)
  | byUS_82 («facts» : TaxLaw.Listed.Moving)
  | byUS_671 («facts» : TaxLaw.TrustIncome.Powers)
  | byUS_1461 («facts» : TaxLaw.Withheld.Agent)
  | byUS_1462 («facts» : TaxLaw.Withheld.Agent)
  deriving Repr, ToJson, FromJson

inductive SpecificOtherIncomeResult where
  | test (value : SourceReading.Decision (Bool))
  | resultUS_64 (value : SourceReading.Decision (Int × String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultUS_741 (value : SourceReading.Decision (TaxLaw.FirmPartner.Gain))
  | resultUS_742 (value : SourceReading.Decision (TaxLaw.Wealth.Basis))
  | resultUS_878 (value : SourceReading.Decision (List String))
  | resultUS_671 (value : SourceReading.Decision (TaxLaw.TrustIncome.OwnerSplit))
  | resultUS_1461 (value : SourceReading.Decision (Nat × Nat))
  | resultUS_1462 (value : SourceReading.Decision (Nat × Int))
  deriving Repr, ToJson, DecidableEq

def specificOtherIncomePlan : SpecificOtherIncomeTest → Plan SpecificOtherIncomeResult
  | .byUS_442 x =>
    ⟨"US:442",[singleArticle AccountingYear.permissionUS.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_64 x =>
    ⟨"US:64",[singleArticle Definitions.treatGain.rule .resultUS_64
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_65 x =>
    ⟨"US:65",[singleArticle Definitions.treatLoss.rule .resultUS_64
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_1501 x =>
    ⟨"US:1501",[singleArticle Elections.consolidatedReturn.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_612 x =>
    ⟨"US:612",[singleArticle Extraction.mineralBasis.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_581 x =>
    ⟨"US:581",[singleArticle Financial.recognizedBank.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_722 x =>
    ⟨"US:722",[singleArticle FirmPartner.interestCost.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_723 x =>
    ⟨"US:723",[singleArticle FirmPartner.propertyCost.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_741 x =>
    ⟨"US:741",[singleArticle FirmPartner.disposition.rule .resultUS_741
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_742 x =>
    ⟨"US:742",[singleArticle FirmPartner.otherCost.rule .resultUS_742
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_753 x =>
    ⟨"US:753",[singleArticle FirmPartner.posthumous.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_2002 x =>
    ⟨"US:2002",[singleArticle GST.estatePayment.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_2203 x =>
    ⟨"US:2203",[singleArticle GST.executor.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_878 x =>
    ⟨"US:878",[singleArticle International.charityReferences.rule .resultUS_878
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_78 x =>
    ⟨"US:78",[singleArticle Listed.foreignDividend.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_82 x =>
    ⟨"US:82",[singleArticle Listed.moving.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_671 x =>
    ⟨"US:671",[singleArticle TrustIncome.attribution.rule .resultUS_671
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_1461 x =>
    ⟨"US:1461",[singleArticle Withheld.agentPays.rule .resultUS_1461
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_1462 x =>
    ⟨"US:1462",[singleArticle Withheld.recipientCredit.rule .resultUS_1462
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificOtherIncomeRule := readPlan specificOtherIncomePlan
theorem specificOtherIncome_cases (k : String) (x : SpecificOtherIncomeTest) (v : Judgments SpecificOtherIncomeResult) :
    resolve (specificOtherIncomeRule k) x = some v ↔ permits (specificOtherIncomeRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
