import TaxLaw.StatuteResult
import TaxLaw.Residency

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactResidencyInput where
  | readCA_17015 («input» : Option Bool)
  deriving Repr, ToJson, FromJson

inductive EnactResidencyValue where
  | outCA_17015 (value : SourceReading.Decision (Option Bool))
  deriving Repr, ToJson, DecidableEq

def enactResidencyPlan : EnactResidencyInput → Plan EnactResidencyValue
  | .readCA_17015 x =>
    ⟨"17015",[SingleDecisionsLaw.singleArticle Residency.nonresidents.rule .outCA_17015
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactResidencyRule := readPlan enactResidencyPlan
theorem enactResidency_cases (k : String) (x : EnactResidencyInput) (v : Judgments EnactResidencyValue) :
    resolve (enactResidencyRule k) x = some v ↔ permits (enactResidencyRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
