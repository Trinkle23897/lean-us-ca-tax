import TaxLaw.SingleArticleOutcomes
import TaxLaw.GrantRecovery
import TaxLaw.HistoricalGrants
import TaxLaw.IndividualRules
import TaxLaw.PastOwner

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificIncomeFromCA_195_96Test where
  | byCA_195_96 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_195_99 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_1 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_2 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_3 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_5 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_61 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_62 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_63 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_65 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_66 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_67 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_7 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_8 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_91 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_92 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_94 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_95 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_96 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_97 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_98 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_99 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_196_9 («facts» : TaxLaw.Weather.Reconcile)
  | byCA_198_1 («eligibleOrdinanceDateFiscal» : Bool × TaxLaw.Date × Nat)
  deriving Repr, ToJson, FromJson

inductive SpecificIncomeFromCA_195_96Result where
  | resultCA_195_96 (value : SourceReading.Decision (Option TaxLaw.Date × Option TaxLaw.Date × Nat))
  | resultCA_196_1 (value : SourceReading.Decision (Nat × Bool × Option Nat × Nat))
  | resultCA_196_3 (value : SourceReading.Decision (Nat × Bool × Nat × Nat))
  | resultCA_198_1 (value : SourceReading.Decision (Nat × String))
  deriving Repr, ToJson, DecidableEq

def specificIncomeFromCA_195_96Plan : SpecificIncomeFromCA_195_96Test → Plan SpecificIncomeFromCA_195_96Result
  | .byCA_195_96 x =>
    ⟨"195.96",[singleArticle Weather.record195_96.rule .resultCA_195_96
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_195_99 x =>
    ⟨"195.99",[singleArticle Weather.record195_99.rule .resultCA_195_96
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_1 x =>
    ⟨"196.1",[singleArticle Weather.record196_1.rule .resultCA_196_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_2 x =>
    ⟨"196.2",[singleArticle Weather.record196_2.rule .resultCA_195_96
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_3 x =>
    ⟨"196.3",[singleArticle Weather.record196_3.rule .resultCA_196_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_5 x =>
    ⟨"196.5",[singleArticle Weather.record196_5.rule .resultCA_195_96
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_61 x =>
    ⟨"196.61",[singleArticle Weather.record196_61.rule .resultCA_196_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_62 x =>
    ⟨"196.62",[singleArticle Weather.record196_62.rule .resultCA_195_96
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_63 x =>
    ⟨"196.63",[singleArticle Weather.record196_63.rule .resultCA_196_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_65 x =>
    ⟨"196.65",[singleArticle Weather.record196_65.rule .resultCA_196_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_66 x =>
    ⟨"196.66",[singleArticle Weather.record196_66.rule .resultCA_195_96
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_67 x =>
    ⟨"196.67",[singleArticle Weather.record196_67.rule .resultCA_196_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_7 x =>
    ⟨"196.7",[singleArticle Weather.record196_7.rule .resultCA_196_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_8 x =>
    ⟨"196.8",[singleArticle Weather.record196_8.rule .resultCA_195_96
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_91 x =>
    ⟨"196.91",[singleArticle Weather.record196_91.rule .resultCA_196_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_92 x =>
    ⟨"196.92",[singleArticle Weather.record196_92.rule .resultCA_195_96
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_94 x =>
    ⟨"196.94",[singleArticle Weather.record196_94.rule .resultCA_196_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_95 x =>
    ⟨"196.95",[singleArticle Weather.record196_95.rule .resultCA_195_96
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_96 x =>
    ⟨"196.96",[singleArticle Weather.record196_96.rule .resultCA_196_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_97 x =>
    ⟨"196.97",[singleArticle Weather.record196_97.rule .resultCA_196_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_98 x =>
    ⟨"196.98",[singleArticle Weather.record196_98.rule .resultCA_195_96
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_99 x =>
    ⟨"196.99",[singleArticle Weather.record196_99.rule .resultCA_196_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_196_9 x =>
    ⟨"196.9",[singleArticle Weather.record196_9.rule .resultCA_196_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .byCA_198_1 x =>
    ⟨"198.1",[singleArticle Weather.extension1990.rule .resultCA_198_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificIncomeFromCA_195_96Rule := readPlan specificIncomeFromCA_195_96Plan
theorem specificIncomeFromCA_195_96_cases (k : String) (x : SpecificIncomeFromCA_195_96Test) (v : Judgments SpecificIncomeFromCA_195_96Result) :
    resolve (specificIncomeFromCA_195_96Rule k) x = some v ↔ permits (specificIncomeFromCA_195_96Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
