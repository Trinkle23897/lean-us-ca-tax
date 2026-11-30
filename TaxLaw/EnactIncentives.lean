import TaxLaw.StatuteResult
import TaxLaw.AffordableCredit

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactIncentivesInput where
  | readCA_17057_5 («input» : Nat × Nat)
  | readCA_23610_4 («input» : Nat × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactIncentivesValue where
  | outCA_17057_5 (value : SourceReading.Decision (Nat × String))
  deriving Repr, ToJson, DecidableEq

def enactIncentivesPlan : EnactIncentivesInput → Plan EnactIncentivesValue
  | .readCA_17057_5 x =>
    ⟨"17057.5",[SingleDecisionsLaw.singleArticle Incentives.needInProject.rule .outCA_17057_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23610_4 x =>
    ⟨"23610.4",[SingleDecisionsLaw.singleArticle Incentives.needCorporate.rule .outCA_17057_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactIncentivesRule := readPlan enactIncentivesPlan
theorem enactIncentives_cases (k : String) (x : EnactIncentivesInput) (v : Judgments EnactIncentivesValue) :
    resolve (enactIncentivesRule k) x = some v ↔ permits (enactIncentivesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
