import TaxLaw.StatuteResult
import TaxLaw.UsefulLife

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactMachineInput where
  | readCA_24352 («input» : Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactMachineValue where
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactMachinePlan : EnactMachineInput → Plan EnactMachineValue
  | .readCA_24352 x =>
    ⟨"24352",[SingleDecisionsLaw.singleArticle Machine.switchSL.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactMachineRule := readPlan enactMachinePlan
theorem enactMachine_cases (k : String) (x : EnactMachineInput) (v : Judgments EnactMachineValue) :
    resolve (enactMachineRule k) x = some v ↔ permits (enactMachineRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
