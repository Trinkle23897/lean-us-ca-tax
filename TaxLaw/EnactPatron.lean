import TaxLaw.StatuteResult
import TaxLaw.Patronage

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactPatronInput where
  | readCA_24401 («input» : Nat × Nat)
  | readCA_24403 («input» : Bool × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactPatronValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactPatronPlan : EnactPatronInput → Plan EnactPatronValue
  | .readCA_24401 x =>
    ⟨"24401",[SingleDecisionsLaw.singleArticle Patron.additional.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_24403 x =>
    ⟨"24403",[SingleDecisionsLaw.singleArticle Patron.withdrawable.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactPatronRule := readPlan enactPatronPlan
theorem enactPatron_cases (k : String) (x : EnactPatronInput) (v : Judgments EnactPatronValue) :
    resolve (enactPatronRule k) x = some v ↔ permits (enactPatronRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
