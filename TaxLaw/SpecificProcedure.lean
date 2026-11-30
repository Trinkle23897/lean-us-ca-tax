import TaxLaw.SingleArticleOutcomes
import TaxLaw.AppealStay
import TaxLaw.AssessmentPriorities
import TaxLaw.ErrantRefund
import TaxLaw.FailureToPay
import TaxLaw.OverpaidChecks
import TaxLaw.ReferredDebts
import TaxLaw.ReturnConfidentiality

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificProcedureTest where
  | byCA_19120 («facts» : TaxLaw.Disputes.ErrorRefund)
  | byCA_19295_2 («facts» : TaxLaw.Date)
  | byCA_19295 («facts» : TaxLaw.Date)
  | byCA_19178 («facts» : TaxLaw.Preparers.Aided)
  | byCA_19542_3 («willfullyBroke195045DivulgenceRule» : Bool)
  | byCA_19706 («facts» : TaxLaw.Proceedings.Exposed)
  | byUS_7201 («facts» : TaxLaw.Proceedings.Exposed)
  | byUS_7203 («facts» : TaxLaw.Proceedings.Exposed)
  | byUS_7483 («facts» : TaxLaw.Proceedings.Appeal)
  | byUS_7486 («facts» : TaxLaw.Proceedings.Appeal)
  | byUS_6407 («facts» : TaxLaw.Date)
  deriving Repr, ToJson, FromJson

inductive SpecificProcedureResult where
  | resultCA_19120 (value : SourceReading.Decision (TaxLaw.Date))
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_19542_3 (value : SourceReading.Decision (TaxLaw.Proceedings.Printed × String))
  | resultUS_7201 (value : SourceReading.Decision (TaxLaw.Proceedings.Printed))
  | resultUS_7483 (value : SourceReading.Decision (California.Date × Bool))
  | resultUS_7486 (value : SourceReading.Decision (Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def specificProcedurePlan : SpecificProcedureTest → Plan SpecificProcedureResult
  | .byCA_19120 x =>
    ⟨"19120",[singleArticle Disputes.mistaken.rule .resultCA_19120
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19295_2 x =>
    ⟨"19295.2",[singleArticle DueProcess.sunsetPaid.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19295 x =>
    ⟨"19295",[singleArticle DueProcess.sunsetGrant.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19178 x =>
    ⟨"19178",[singleArticle Preparers.aiding.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19542_3 x =>
    ⟨"19542.3",[singleArticle Proceedings.softwarePrivate.rule .resultCA_19542_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_19706 x =>
    ⟨"19706",[singleArticle Proceedings.intent.rule .resultCA_19542_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_7201 x =>
    ⟨"US:7201",[singleArticle Proceedings.attempt.rule .resultUS_7201
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_7203 x =>
    ⟨"US:7203",[singleArticle Proceedings.deliberateNonpayment.rule .resultUS_7201
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_7483 x =>
    ⟨"US:7483",[singleArticle Proceedings.appealWindow.rule .resultUS_7483
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_7486 x =>
    ⟨"US:7486",[singleArticle Proceedings.postAppeal.rule .resultUS_7486
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byUS_6407 x =>
    ⟨"US:6407",[singleArticle ReleaseRefund.whenAllowed.rule .resultCA_19120
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificProcedureRule := readPlan specificProcedurePlan
theorem specificProcedure_cases (k : String) (x : SpecificProcedureTest) (v : Judgments SpecificProcedureResult) :
    resolve (specificProcedureRule k) x = some v ↔ permits (specificProcedureRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
