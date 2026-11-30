import TaxLaw.StatuteResult
import TaxLaw.GSTFlow
import TaxLaw.Generations

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactGSTInput where
  | readUS_2515 («input» : Nat × Option TaxLaw.GST.Event × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactGSTValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactGSTPlan : EnactGSTInput → Plan EnactGSTValue
  | .readUS_2515 x =>
    ⟨"US:2515",[SingleDecisionsLaw.singleArticle GST.increased.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactGSTRule := readPlan enactGSTPlan
theorem enactGST_cases (k : String) (x : EnactGSTInput) (v : Judgments EnactGSTValue) :
    resolve (enactGSTRule k) x = some v ↔ permits (enactGSTRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
