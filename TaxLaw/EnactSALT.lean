import TaxLaw.StatuteResult
import TaxLaw.TaxDeduction

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactSALTInput where
  | readCA_17139_5 («input» : Bool × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactSALTValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactSALTPlan : EnactSALTInput → Plan EnactSALTValue
  | .readCA_17139_5 x =>
    ⟨"17139.5",[SingleDecisionsLaw.singleArticle SALT.smogInterest.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactSALTRule := readPlan enactSALTPlan
theorem enactSALT_cases (k : String) (x : EnactSALTInput) (v : Judgments EnactSALTValue) :
    resolve (enactSALTRule k) x = some v ↔ permits (enactSALTRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
