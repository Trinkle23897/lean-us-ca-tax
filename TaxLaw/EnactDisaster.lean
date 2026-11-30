import TaxLaw.StatuteFormats
import TaxLaw.Wildfire

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactDisasterInput where
  | readCA_17158_5 («input» : TaxLaw.Disaster.Authority)
  deriving Repr, ToJson, FromJson

inductive EnactDisasterValue where
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactDisasterPlan : EnactDisasterInput → Plan EnactDisasterValue
  | .readCA_17158_5 x =>
    ⟨"17158.5",[SingleDecisionsLaw.singleArticle Disaster.stateDeclinesFireAct.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactDisasterRule := readPlan enactDisasterPlan
theorem enactDisaster_cases (k : String) (x : EnactDisasterInput) (v : Judgments EnactDisasterValue) :
    resolve (enactDisasterRule k) x = some v ↔ permits (enactDisasterRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
