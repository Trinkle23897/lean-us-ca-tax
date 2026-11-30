import TaxLaw.StatuteFormats
import TaxLaw.Dependents

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactPersonalCreditInput where
  | readCA_17056 («input» : Bool × TaxLaw.PersonalCredit.DependencyQuery)
  deriving Repr, ToJson, FromJson

inductive EnactPersonalCreditValue where
  | outCA_17056 (value : SourceReading.Decision (TaxLaw.PersonalCredit.DependencyAnswer))
  deriving Repr, ToJson, DecidableEq

def enactPersonalCreditPlan : EnactPersonalCreditInput → Plan EnactPersonalCreditValue
  | .readCA_17056 x =>
    ⟨"17056",[SingleDecisionsLaw.singleArticle PersonalCredit.sameDefinition.rule .outCA_17056
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactPersonalCreditRule := readPlan enactPersonalCreditPlan
theorem enactPersonalCredit_cases (k : String) (x : EnactPersonalCreditInput) (v : Judgments EnactPersonalCreditValue) :
    resolve (enactPersonalCreditRule k) x = some v ↔ permits (enactPersonalCreditRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
