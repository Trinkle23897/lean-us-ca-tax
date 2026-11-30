import TaxLaw.StatuteResult
import TaxLaw.ExemptDividends

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactMutualInput where
  | readCA_17141 («input» : Bool × Nat)
  | readCA_17143 («input» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactMutualValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactMutualPlan : EnactMutualInput → Plan EnactMutualValue
  | .readCA_17141 x =>
    ⟨"17141",[SingleDecisionsLaw.singleArticle Mutual.authority.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17143 x =>
    ⟨"17143",[SingleDecisionsLaw.singleArticle Mutual.overrides.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactMutualRule := readPlan enactMutualPlan
theorem enactMutual_cases (k : String) (x : EnactMutualInput) (v : Judgments EnactMutualValue) :
    resolve (enactMutualRule k) x = some v ↔ permits (enactMutualRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
