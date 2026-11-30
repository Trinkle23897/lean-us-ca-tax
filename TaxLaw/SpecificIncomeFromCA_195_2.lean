import TaxLaw.SingleArticleOutcomes
import TaxLaw.GrantRecovery
import TaxLaw.HistoricalGrants
import TaxLaw.IndividualRules

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificIncomeFromCA_195_2Test where
  | byCA_195_2 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_3 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_4 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_5 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_6 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_71 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_72 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_73 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_77 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_78 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_79 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_7 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_80 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_81 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_82 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_83 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_84 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_85 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_86 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_87 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_88 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_89 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_90 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_91 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_93 («facts» : TaxLaw.Weather.Reconcile)
  deriving Repr, ToJson, FromJson

inductive SpecificIncomeFromCA_195_2Result where
  | resultCA_195_2 (value : SourceReading.Decision (Nat × Bool × Option Nat × Nat))
  | resultCA_195_3 (value : SourceReading.Decision (Option TaxLaw.Date × Option TaxLaw.Date × Nat))
  | resultCA_195_4 (value : SourceReading.Decision (Nat × Bool × Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def specificIncomeFromCA_195_2Plan : SpecificIncomeFromCA_195_2Test → Plan SpecificIncomeFromCA_195_2Result
  | .byCA_195_2 x =>
    ⟨"195.2",[singleArticle Weather.record195_2.rule .resultCA_195_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_3 x =>
    ⟨"195.3",[singleArticle Weather.record195_3.rule .resultCA_195_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_4 x =>
    ⟨"195.4",[singleArticle Weather.record195_4.rule .resultCA_195_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_5 x =>
    ⟨"195.5",[singleArticle Weather.record195_5.rule .resultCA_195_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_6 x =>
    ⟨"195.6",[singleArticle Weather.record195_6.rule .resultCA_195_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_71 x =>
    ⟨"195.71",[singleArticle Weather.record195_71.rule .resultCA_195_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_72 x =>
    ⟨"195.72",[singleArticle Weather.record195_72.rule .resultCA_195_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_73 x =>
    ⟨"195.73",[singleArticle Weather.record195_73.rule .resultCA_195_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_77 x =>
    ⟨"195.77",[singleArticle Weather.record195_77.rule .resultCA_195_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_78 x =>
    ⟨"195.78",[singleArticle Weather.record195_78.rule .resultCA_195_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_79 x =>
    ⟨"195.79",[singleArticle Weather.record195_79.rule .resultCA_195_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_7 x =>
    ⟨"195.7",[singleArticle Weather.record195_7.rule .resultCA_195_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_80 x =>
    ⟨"195.80",[singleArticle Weather.record195_80.rule .resultCA_195_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_81 x =>
    ⟨"195.81",[singleArticle Weather.record195_81.rule .resultCA_195_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_82 x =>
    ⟨"195.82",[singleArticle Weather.record195_82.rule .resultCA_195_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_83 x =>
    ⟨"195.83",[singleArticle Weather.record195_83.rule .resultCA_195_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_84 x =>
    ⟨"195.84",[singleArticle Weather.record195_84.rule .resultCA_195_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_85 x =>
    ⟨"195.85",[singleArticle Weather.record195_85.rule .resultCA_195_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_86 x =>
    ⟨"195.86",[singleArticle Weather.record195_86.rule .resultCA_195_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_87 x =>
    ⟨"195.87",[singleArticle Weather.record195_87.rule .resultCA_195_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_88 x =>
    ⟨"195.88",[singleArticle Weather.record195_88.rule .resultCA_195_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_89 x =>
    ⟨"195.89",[singleArticle Weather.record195_89.rule .resultCA_195_2
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_90 x =>
    ⟨"195.90",[singleArticle Weather.record195_90.rule .resultCA_195_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_91 x =>
    ⟨"195.91",[singleArticle Weather.record195_91.rule .resultCA_195_4
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_93 x =>
    ⟨"195.93",[singleArticle Weather.record195_93.rule .resultCA_195_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificIncomeFromCA_195_2Rule := readPlan specificIncomeFromCA_195_2Plan
theorem specificIncomeFromCA_195_2_cases (k : String) (x : SpecificIncomeFromCA_195_2Test) (v : Judgments SpecificIncomeFromCA_195_2Result) :
    resolve (specificIncomeFromCA_195_2Rule k) x = some v ↔ permits (specificIncomeFromCA_195_2Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
