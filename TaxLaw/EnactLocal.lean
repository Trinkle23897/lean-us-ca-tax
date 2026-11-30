import TaxLaw.StatuteResult
import TaxLaw.BurnsTax

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactLocalInput where
  | readCA_7202_5 («input» : Bool × Nat × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactLocalValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactLocalPlan : EnactLocalInput → Plan EnactLocalValue
  | .readCA_7202_5 x =>
    ⟨"7202.5",[SingleDecisionsLaw.singleArticle Local.redevelopmentCredit.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactLocalRule := readPlan enactLocalPlan
theorem enactLocal_cases (k : String) (x : EnactLocalInput) (v : Judgments EnactLocalValue) :
    resolve (enactLocalRule k) x = some v ↔ permits (enactLocalRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
