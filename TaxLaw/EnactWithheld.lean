import TaxLaw.StatuteResult
import TaxLaw.AbroadPayments
import TaxLaw.AgentLiability

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactWithheldInput where
  | readUS_1444 («input» : Bool × Nat × Nat)
  | readUS_1464 («input» : Nat × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactWithheldValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outUS_1464 (value : SourceReading.Decision (Nat × Bool))
  deriving Repr, ToJson, DecidableEq

def enactWithheldPlan : EnactWithheldInput → Plan EnactWithheldValue
  | .readUS_1444 x =>
    ⟨"US:1444",[SingleDecisionsLaw.singleArticle Withheld.islandCap.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_1464 x =>
    ⟨"US:1464",[SingleDecisionsLaw.singleArticle Withheld.refundAgent.rule .outUS_1464
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactWithheldRule := readPlan enactWithheldPlan
theorem enactWithheld_cases (k : String) (x : EnactWithheldInput) (v : Judgments EnactWithheldValue) :
    resolve (enactWithheldRule k) x = some v ↔ permits (enactWithheldRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
