import TaxLaw.StatuteFormats
import TaxLaw.Registration

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactRegistrationInput where
  | readCA_6291 («input» : TaxLaw.Registration.Use)
  deriving Repr, ToJson, FromJson

inductive EnactRegistrationValue where
  | outCA_6291 (value : SourceReading.Decision (Nat × TaxLaw.Registration.Penalties))
  deriving Repr, ToJson, DecidableEq

def enactRegistrationPlan : EnactRegistrationInput → Plan EnactRegistrationValue
  | .readCA_6291 x =>
    ⟨"6291",[SingleDecisionsLaw.singleArticle Registration.useDue.rule .outCA_6291
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactRegistrationRule := readPlan enactRegistrationPlan
theorem enactRegistration_cases (k : String) (x : EnactRegistrationInput) (v : Judgments EnactRegistrationValue) :
    resolve (enactRegistrationRule k) x = some v ↔ permits (enactRegistrationRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
