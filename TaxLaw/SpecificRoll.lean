import TaxLaw.SingleArticleOutcomes
import TaxLaw.AssessmentError
import TaxLaw.BoardPetition
import TaxLaw.ExemptAcquisition
import TaxLaw.MapEvidence
import TaxLaw.VoidAssessment

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificRollTest where
  | byCA_747 («facts» : TaxLaw.BoardRoll.Petition)
  | byCA_1367 («assessedValuesExemptHomes» : List Nat)
  | byCA_414 («countyAssessorRequested» : Bool)
  | byCA_4841 («errorCarried» : Bool)
  | byCA_4988 («sameYearRealCountyClaims» : List Nat)
  | byCA_5073 («liensCanceled» : Bool)
  | byCA_5086_1 («facts» : TaxLaw.Date)
  deriving Repr, ToJson, FromJson

inductive SpecificRollResult where
  | test (value : SourceReading.Decision (Bool))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | resultCA_414 (value : SourceReading.Decision (List String))
  | resultCA_4988 (value : SourceReading.Decision (Option Nat))
  | resultCA_5086_1 (value : SourceReading.Decision (TaxLaw.Date))
  deriving Repr, ToJson, DecidableEq

def specificRollPlan : SpecificRollTest → Plan SpecificRollResult
  | .byCA_747 x =>
    ⟨"747",[singleArticle BoardRoll.noTotal.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_1367 x =>
    ⟨"1367",[singleArticle EscapeRoll.reportHomes.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_414 x =>
    ⟨"414",[singleArticle EscapeRoll.makeAndModel.rule .resultCA_414
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_4841 x =>
    ⟨"4841",[singleArticle RollRepair.publishAgain.rule .resultCA_414
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_4988 x =>
    ⟨"4988",[singleArticle RollRepair.interplead.rule .resultCA_4988
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_5073 x =>
    ⟨"5073",[singleArticle RollRepair.report.rule .resultCA_414
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_5086_1 x =>
    ⟨"5086.1",[singleArticle RollRepair.whenCancel.rule .resultCA_5086_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificRollRule := readPlan specificRollPlan
theorem specificRoll_cases (k : String) (x : SpecificRollTest) (v : Judgments SpecificRollResult) :
    resolve (specificRollRule k) x = some v ↔ permits (specificRollRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
