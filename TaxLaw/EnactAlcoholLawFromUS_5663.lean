import TaxLaw.StatuteResult
import TaxLaw.ExciseSanctions

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactAlcoholLawFromUS_5663Input where
  | readUS_5663 («input» : Unit)
  deriving Repr, ToJson, FromJson

inductive EnactAlcoholLawFromUS_5663Value where
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactAlcoholLawFromUS_5663Plan : EnactAlcoholLawFromUS_5663Input → Plan EnactAlcoholLawFromUS_5663Value
  | .readUS_5663 x =>
    ⟨"US:5663",[SingleDecisionsLaw.singleArticle AlcoholLaw.commonPunishment.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactAlcoholLawFromUS_5663Rule := readPlan enactAlcoholLawFromUS_5663Plan
theorem enactAlcoholLawFromUS_5663_cases (k : String) (x : EnactAlcoholLawFromUS_5663Input) (v : Judgments EnactAlcoholLawFromUS_5663Value) :
    resolve (enactAlcoholLawFromUS_5663Rule k) x = some v ↔ permits (enactAlcoholLawFromUS_5663Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
