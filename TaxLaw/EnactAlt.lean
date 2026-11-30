import TaxLaw.StatuteResult
import TaxLaw.MinimumCorpCA

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactAltInput where
  | readCA_23455_5 («input» : TaxLaw.Alt.CATax × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactAltValue where
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactAltPlan : EnactAltInput → Plan EnactAltValue
  | .readCA_23455_5 x =>
    ⟨"23455.5",[SingleDecisionsLaw.singleArticle Alt.caSmallRule.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactAltRule := readPlan enactAltPlan
theorem enactAlt_cases (k : String) (x : EnactAltInput) (v : Judgments EnactAltValue) :
    resolve (enactAltRule k) x = some v ↔ permits (enactAltRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
