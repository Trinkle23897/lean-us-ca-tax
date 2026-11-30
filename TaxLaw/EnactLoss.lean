import TaxLaw.StatuteResult
import TaxLaw.OperatingRules

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactLossInput where
  | readCA_17276_22 («input» : Bool × Nat)
  | readCA_24416_22 («input» : Bool × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactLossValue where
  | outCA_17276_22 (value : SourceReading.Decision (Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def enactLossPlan : EnactLossInput → Plan EnactLossValue
  | .readCA_17276_22 x =>
    ⟨"17276.22",[SingleDecisionsLaw.singleArticle Loss.individualTwenty.rule .outCA_17276_22
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24416_22 x =>
    ⟨"24416.22",[SingleDecisionsLaw.singleArticle Loss.companyTwenty.rule .outCA_17276_22
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactLossRule := readPlan enactLossPlan
theorem enactLoss_cases (k : String) (x : EnactLossInput) (v : Judgments EnactLossValue) :
    resolve (enactLossRule k) x = some v ↔ permits (enactLossRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
