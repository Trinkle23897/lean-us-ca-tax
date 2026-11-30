import TaxLaw.StatuteResult
import TaxLaw.EmployeeBenefits

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactFringeInput where
  | readCA_17149_1 («input» : Nat × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactFringeValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactFringePlan : EnactFringeInput → Plan EnactFringeValue
  | .readCA_17149_1 x =>
    ⟨"17149.1",[SingleDecisionsLaw.singleArticle Fringe.cycling.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactFringeRule := readPlan enactFringePlan
theorem enactFringe_cases (k : String) (x : EnactFringeInput) (v : Judgments EnactFringeValue) :
    resolve (enactFringeRule k) x = some v ↔ permits (enactFringeRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
