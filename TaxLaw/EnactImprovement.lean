import TaxLaw.StatuteFormats
import TaxLaw.OpeningBusiness

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactImprovementInput where
  | readCA_24355_5 («input» : TaxLaw.Improvement.Intangible)
  | readCA_24364 («input» : TaxLaw.Improvement.Circulation)
  | readCA_24373 («input» : TaxLaw.Improvement.Lease)
  deriving Repr, ToJson, FromJson

inductive EnactImprovementValue where
  | outCA_24355_5 (value : SourceReading.Decision (Nat × Nat × Nat × Nat))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactImprovementPlan : EnactImprovementInput → Plan EnactImprovementValue
  | .readCA_24355_5 x =>
    ⟨"24355.5",[SingleDecisionsLaw.singleArticle Improvement.stateIntangible.rule .outCA_24355_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24364 x =>
    ⟨"24364",[SingleDecisionsLaw.singleArticle Improvement.readers.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24373 x =>
    ⟨"24373",[SingleDecisionsLaw.singleArticle Improvement.stateLease.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactImprovementRule := readPlan enactImprovementPlan
theorem enactImprovement_cases (k : String) (x : EnactImprovementInput) (v : Judgments EnactImprovementValue) :
    resolve (enactImprovementRule k) x = some v ↔ permits (enactImprovementRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
