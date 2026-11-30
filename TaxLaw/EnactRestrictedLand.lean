import TaxLaw.StatuteResult
import TaxLaw.ForestParcels

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactRestrictedLandInput where
  | readCA_432 («requiredRuleCompliesAPA» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactRestrictedLandValue where
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactRestrictedLandPlan : EnactRestrictedLandInput → Plan EnactRestrictedLandValue
  | .readCA_432 x =>
    ⟨"432",[SingleDecisionsLaw.singleArticle RestrictedLand.regulatoryProcedure.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactRestrictedLandRule := readPlan enactRestrictedLandPlan
theorem enactRestrictedLand_cases (k : String) (x : EnactRestrictedLandInput) (v : Judgments EnactRestrictedLandValue) :
    resolve (enactRestrictedLandRule k) x = some v ↔ permits (enactRestrictedLandRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
