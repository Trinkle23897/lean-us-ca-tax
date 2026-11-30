import TaxLaw.SingleArticleOutcomes
import TaxLaw.CarrierAssessment
import TaxLaw.CarrierEnforce
import TaxLaw.CarrierPrepay
import TaxLaw.CarrierReceipts
import TaxLaw.CarrierRefund
import TaxLaw.CarrierReturns
import TaxLaw.CarrierScope
import TaxLaw.CarrierSuit
import TaxLaw.IndividualRules
import TaxLaw.MarineYears

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificInsuranceFromCA_12101Test where
  | byCA_12101 («facts» : TaxLaw.Insurers.Sea)
  | byCA_12102 («facts» : TaxLaw.Insurers.LocalLevy)
  | byCA_12105 («facts» : TaxLaw.Insurers.Sea)
  | byCA_12106 («facts» : TaxLaw.Insurers.Port)
  | byCA_12221 («facts» : TaxLaw.Insurers.Collect)
  | byCA_12222 («facts» : TaxLaw.Insurers.Deposit)
  | byCA_12232 («facts» : TaxLaw.Insurers.TitleKind)
  | byCA_12240 («facts» : TaxLaw.Insurers.Plan)
  | byCA_12241 («facts» : TaxLaw.Insurers.Plan)
  | byCA_12259 («facts» : TaxLaw.Insurers.DepositPlan)
  | byCA_12411 («returnReceived» : Bool)
  | byCA_12424 («facts» : TaxLaw.Insurers.Exam)
  | byCA_12435 («notice» : Bool)
  | byCA_12682 («judgmentRecovered» : Bool)
  | byCA_12802 («facts» : TaxLaw.Insurers.License)
  | byCA_12803 («facts» : TaxLaw.Insurers.License)
  | byCA_12978 («facts» : TaxLaw.Insurers.Demand)
  | byCA_13103 («facts» : TaxLaw.Insurers.RefundAction)
  | byCA_13104 («facts» : TaxLaw.Insurers.RefundAction)
  | byCA_13151 («facts» : TaxLaw.Insurers.Debt)
  deriving Repr, ToJson, FromJson

inductive SpecificInsuranceFromCA_12101Result where
  | resultCA_12101 (value : SourceReading.Decision (TaxLaw.Insurers.SeaResult))
  | test (value : SourceReading.Decision (Bool))
  | signedAmountOrCount (value : SourceReading.Decision (Int))
  | resultCA_12221 (value : SourceReading.Decision (Option Nat × Int))
  | resultCA_12222 (value : SourceReading.Decision (Bool × Nat × Nat))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_12411 (value : SourceReading.Decision (TaxLaw.Insurers.Office × TaxLaw.Insurers.Office × String))
  | resultCA_12424 (value : SourceReading.Decision (Option Nat))
  | resultCA_12435 (value : SourceReading.Decision (List TaxLaw.Insurers.Office × String))
  | resultCA_12682 (value : SourceReading.Decision (TaxLaw.Insurers.Office))
  | resultCA_12802 (value : SourceReading.Decision (Nat × Bool))
  | resultCA_12978 (value : SourceReading.Decision (TaxLaw.Date × Bool))
  | resultCA_13103 (value : SourceReading.Decision (Bool × String))
  | resultCA_13151 (value : SourceReading.Decision (Nat × String))
  deriving Repr, ToJson, DecidableEq

def specificInsuranceFromCA_12101Plan : SpecificInsuranceFromCA_12101Test → Plan SpecificInsuranceFromCA_12101Result
  | .byCA_12101 x =>
    ⟨"12101",[singleArticle Insurers.seaBasis.rule .resultCA_12101
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12102 x =>
    ⟨"12102",[singleArticle Insurers.displacedSea.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12105 x =>
    ⟨"12105",[singleArticle Insurers.seaAdjustment.rule .resultCA_12101
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12106 x =>
    ⟨"12106",[singleArticle Insurers.seaRefunds.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12221 x =>
    ⟨"12221",[singleArticle Insurers.basis2025.rule .resultCA_12221
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12222 x =>
    ⟨"12222",[singleArticle Insurers.purchaseElection.rule .resultCA_12222
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12232 x =>
    ⟨"12232",[singleArticle Insurers.plantRecordIncome.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12240 x =>
    ⟨"12240",[singleArticle Insurers.managedBasis.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12241 x =>
    ⟨"12241",[singleArticle Insurers.capitation.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12259 x =>
    ⟨"12259",[singleArticle Insurers.equalPrepayment.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12411 x =>
    ⟨"12411",[singleArticle Insurers.copyToBoard.rule .resultCA_12411
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12424 x =>
    ⟨"12424",[singleArticle Insurers.onProposal.rule .resultCA_12424
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12435 x =>
    ⟨"12435",[singleArticle Insurers.notifyOfficials.rule .resultCA_12435
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12682 x =>
    ⟨"12682",[singleArticle Insurers.governmentPayment.rule .resultCA_12682
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12802 x =>
    ⟨"12802",[singleArticle Insurers.revokeCertificate.rule .resultCA_12802
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12803 x =>
    ⟨"12803",[singleArticle Insurers.restoreCertificate.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_12978 x =>
    ⟨"12978",[singleArticle Insurers.refundLimit.rule .resultCA_12978
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13103 x =>
    ⟨"13103",[singleArticle Insurers.afterLetter.rule .resultCA_13103
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13104 x =>
    ⟨"13104",[singleArticle Insurers.unaddressed.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_13151 x =>
    ⟨"13151",[singleArticle Insurers.transmitCollected.rule .resultCA_13151
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificInsuranceFromCA_12101Rule := readPlan specificInsuranceFromCA_12101Plan
theorem specificInsuranceFromCA_12101_cases (k : String) (x : SpecificInsuranceFromCA_12101Test) (v : Judgments SpecificInsuranceFromCA_12101Result) :
    resolve (specificInsuranceFromCA_12101Rule k) x = some v ↔ permits (specificInsuranceFromCA_12101Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
