import TaxLaw.StatuteResult
import TaxLaw.CoverageLetters

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactMandatedInput where
  | readCA_61040 («invalidity» : Bool) («remainderOperable» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactMandatedValue where
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactMandatedPlan : EnactMandatedInput → Plan EnactMandatedValue
  | .readCA_61040 x1 x2 =>
    ⟨"61040",[SingleDecisionsLaw.singleArticle Mandated.otherProvision.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactMandatedRule := readPlan enactMandatedPlan
theorem enactMandated_cases (k : String) (x : EnactMandatedInput) (v : Judgments EnactMandatedValue) :
    resolve (enactMandatedRule k) x = some v ↔ permits (enactMandatedRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
