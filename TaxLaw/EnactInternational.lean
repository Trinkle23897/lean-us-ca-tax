import TaxLaw.StatuteResult
import TaxLaw.IslandResidence

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactInternationalInput where
  | readUS_6688 («unusedField1» : Bool) («unusedField2» : Bool) («failuresNotExcused» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactInternationalValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactInternationalPlan : EnactInternationalInput → Plan EnactInternationalValue
  | .readUS_6688 x1 x2 x3 =>
    ⟨"US:6688",[SingleDecisionsLaw.singleArticle International.failure6688.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩

def enactInternationalRule := readPlan enactInternationalPlan
theorem enactInternational_cases (k : String) (x : EnactInternationalInput) (v : Judgments EnactInternationalValue) :
    resolve (enactInternationalRule k) x = some v ↔ permits (enactInternationalRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
