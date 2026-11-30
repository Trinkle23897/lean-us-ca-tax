import TaxLaw.StatuteResult
import TaxLaw.VehicleFlow

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactVehicleFlowInput where
  | readCA_6204 («input» : Nat × Nat × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactVehicleFlowValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactVehicleFlowPlan : EnactVehicleFlowInput → Plan EnactVehicleFlowValue
  | .readCA_6204 x =>
    ⟨"6204",[SingleDecisionsLaw.singleArticle VehicleFlow.retailDebt.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactVehicleFlowRule := readPlan enactVehicleFlowPlan
theorem enactVehicleFlow_cases (k : String) (x : EnactVehicleFlowInput) (v : Judgments EnactVehicleFlowValue) :
    resolve (enactVehicleFlowRule k) x = some v ↔ permits (enactVehicleFlowRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
