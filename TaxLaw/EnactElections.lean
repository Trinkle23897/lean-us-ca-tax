import TaxLaw.StatuteResult
import TaxLaw.Affiliated

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactElectionsInput where
  | readUS_1502 («input» : Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactElectionsValue where
  | outUS_1502 (value : SourceReading.Decision (List String))
  deriving Repr, ToJson, DecidableEq

def enactElectionsPlan : EnactElectionsInput → Plan EnactElectionsValue
  | .readUS_1502 x =>
    ⟨"US:1502",[SingleDecisionsLaw.singleArticle Elections.consolidationPower.rule .outUS_1502
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactElectionsRule := readPlan enactElectionsPlan
theorem enactElections_cases (k : String) (x : EnactElectionsInput) (v : Judgments EnactElectionsValue) :
    resolve (enactElectionsRule k) x = some v ↔ permits (enactElectionsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
