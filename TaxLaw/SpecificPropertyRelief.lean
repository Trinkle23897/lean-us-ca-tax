import TaxLaw.SingleArticleOutcomes
import TaxLaw.NonprofitUse

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive SpecificPropertyReliefTest where
  | byCA_214_3 («facts» : TaxLaw.WelfareLand.Nonprofit)
  deriving Repr, ToJson, FromJson

inductive SpecificPropertyReliefResult where
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def specificPropertyReliefPlan : SpecificPropertyReliefTest → Plan SpecificPropertyReliefResult
  | .byCA_214_3 x =>
    ⟨"214.3",[singleArticle WelfareLand.ancient.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def specificPropertyReliefRule := readPlan specificPropertyReliefPlan
theorem specificPropertyRelief_cases (k : String) (x : SpecificPropertyReliefTest) (v : Judgments SpecificPropertyReliefResult) :
    resolve (specificPropertyReliefRule k) x = some v ↔ permits (specificPropertyReliefRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
