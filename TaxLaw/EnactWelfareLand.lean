import TaxLaw.StatuteResult
import TaxLaw.NonprofitUse

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactWelfareLandInput where
  | readCA_214_10 («inScope» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactWelfareLandValue where
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactWelfareLandPlan : EnactWelfareLandInput → Plan EnactWelfareLandValue
  | .readCA_214_10 x =>
    ⟨"214.10",[SingleDecisionsLaw.singleArticle WelfareLand.publicSource.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactWelfareLandRule := readPlan enactWelfareLandPlan
theorem enactWelfareLand_cases (k : String) (x : EnactWelfareLandInput) (v : Judgments EnactWelfareLandValue) :
    resolve (enactWelfareLandRule k) x = some v ↔ permits (enactWelfareLandRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
