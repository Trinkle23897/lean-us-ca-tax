import TaxLaw.StatuteResult
import TaxLaw.GivingRules

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactCharityInput where
  | readCA_24357_3 («input» : Nat × Nat × Option Nat)
  | readCA_24357_6 («input» : Bool × Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactCharityValue where
  | outCA_24357_3 (value : SourceReading.Decision (Nat × Nat))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactCharityPlan : EnactCharityInput → Plan EnactCharityValue
  | .readCA_24357_3 x =>
    ⟨"24357.3",[SingleDecisionsLaw.singleArticle Charity.futureEstate.rule .outCA_24357_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24357_6 x =>
    ⟨"24357.6",[SingleDecisionsLaw.singleArticle Charity.legislation.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactCharityRule := readPlan enactCharityPlan
theorem enactCharity_cases (k : String) (x : EnactCharityInput) (v : Judgments EnactCharityValue) :
    resolve (enactCharityRule k) x = some v ↔ permits (enactCharityRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
