import TaxLaw.StatuteResult
import TaxLaw.InterestRules

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactInterestInput where
  | readCA_17230 («input» : Bool × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactInterestValue where
  | outCA_17230 (value : SourceReading.Decision (String × Nat))
  deriving Repr, ToJson, DecidableEq

def enactInterestPlan : EnactInterestInput → Plan EnactInterestValue
  | .readCA_17230 x =>
    ⟨"17230",[SingleDecisionsLaw.singleArticle Interest.agencyPayment.rule .outCA_17230
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactInterestRule := readPlan enactInterestPlan
theorem enactInterest_cases (k : String) (x : EnactInterestInput) (v : Judgments EnactInterestValue) :
    resolve (enactInterestRule k) x = some v ↔ permits (enactInterestRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
