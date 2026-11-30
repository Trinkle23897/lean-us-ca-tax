import TaxLaw.StatuteResult
import TaxLaw.VeteranClaim

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactReliefInput where
  | readCA_205_1 («input» : Bool × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactReliefValue where
  | outCA_205_1 (value : SourceReading.Decision (Nat × Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def enactReliefPlan : EnactReliefInput → Plan EnactReliefValue
  | .readCA_205_1 x =>
    ⟨"205.1",[SingleDecisionsLaw.singleArticle Relief.rerated.rule .outCA_205_1
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactReliefRule := readPlan enactReliefPlan
theorem enactRelief_cases (k : String) (x : EnactReliefInput) (v : Judgments EnactReliefValue) :
    resolve (enactReliefRule k) x = some v ↔ permits (enactReliefRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
