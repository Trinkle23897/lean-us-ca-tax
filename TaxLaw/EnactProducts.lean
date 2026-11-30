import TaxLaw.StatuteResult
import TaxLaw.FoodProducts
import TaxLaw.IndividualRules
import TaxLaw.IndustrialProducts

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactProductsInput where
  | readCA_6351 («input» : Nat × Nat)
  | readCA_6363_9 («input» : TaxLaw.Date × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactProductsValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactProductsPlan : EnactProductsInput → Plan EnactProductsValue
  | .readCA_6351 x =>
    ⟨"6351",[SingleDecisionsLaw.singleArticle Products.excludeFromMeasure.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_6363_9 x =>
    ⟨"6363.9",[SingleDecisionsLaw.singleArticle Products.diapers.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactProductsRule := readPlan enactProductsPlan
theorem enactProducts_cases (k : String) (x : EnactProductsInput) (v : Judgments EnactProductsValue) :
    resolve (enactProductsRule k) x = some v ↔ permits (enactProductsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
