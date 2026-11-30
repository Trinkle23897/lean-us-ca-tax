import TaxLaw.StatuteFormats
import TaxLaw.AtRisk
import TaxLaw.PassiveRules

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactPassiveInput where
  | readCA_24691 («input» : TaxLaw.Passive.RiskSubject)
  deriving Repr, ToJson, FromJson

inductive EnactPassiveValue where
  | outCA_24691 (value : SourceReading.Decision (TaxLaw.Passive.Limited))
  deriving Repr, ToJson, DecidableEq

def enactPassivePlan : EnactPassiveInput → Plan EnactPassiveValue
  | .readCA_24691 x =>
    ⟨"24691",[SingleDecisionsLaw.singleArticle Passive.stateRisk.rule .outCA_24691
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactPassiveRule := readPlan enactPassivePlan
theorem enactPassive_cases (k : String) (x : EnactPassiveInput) (v : Judgments EnactPassiveValue) :
    resolve (enactPassiveRule k) x = some v ↔ permits (enactPassiveRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
