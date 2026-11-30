import TaxLaw.StatuteFormats
import TaxLaw.PensionEvents
import TaxLaw.RetirementIncome
import TaxLaw.RetirementState

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactPensionInput where
  | readCA_17506 («input» : TaxLaw.Pension.Extra)
  | readCA_17508 («input» : Bool × List Nat)
  deriving Repr, ToJson, FromJson

inductive EnactPensionValue where
  | outCA_17506 (value : SourceReading.Decision (TaxLaw.Pension.Recovery))
  | outCA_17508 (value : SourceReading.Decision (Nat × List Nat))
  deriving Repr, ToJson, DecidableEq

def enactPensionPlan : EnactPensionInput → Plan EnactPensionValue
  | .readCA_17506 x =>
    ⟨"17506",[SingleDecisionsLaw.singleArticle Pension.worker403.rule .outCA_17506
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17508 x =>
    ⟨"17508",[SingleDecisionsLaw.singleArticle Pension.disclosure.rule .outCA_17508
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactPensionRule := readPlan enactPensionPlan
theorem enactPension_cases (k : String) (x : EnactPensionInput) (v : Judgments EnactPensionValue) :
    resolve (enactPensionRule k) x = some v ↔ permits (enactPensionRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
