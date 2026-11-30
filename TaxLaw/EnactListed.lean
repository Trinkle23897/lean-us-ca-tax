import TaxLaw.StatuteResult
import TaxLaw.ListedIncome

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactListedInput where
  | readCA_17090 («input» : Nat × Nat)
  | readCA_24275 («input» : Bool × Nat)
  | readUS_88 («input» : Bool × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactListedValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactListedPlan : EnactListedInput → Plan EnactListedValue
  | .readCA_17090 x =>
    ⟨"17090",[SingleDecisionsLaw.singleArticle Listed.parking.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24275 x =>
    ⟨"24275",[SingleDecisionsLaw.singleArticle Listed.nuclearCA.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_88 x =>
    ⟨"US:88",[SingleDecisionsLaw.singleArticle Listed.nuclear.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactListedRule := readPlan enactListedPlan
theorem enactListed_cases (k : String) (x : EnactListedInput) (v : Judgments EnactListedValue) :
    resolve (enactListedRule k) x = some v ↔ permits (enactListedRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
