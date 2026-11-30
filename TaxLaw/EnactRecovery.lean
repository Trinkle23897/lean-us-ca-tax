import TaxLaw.StatuteResult
import TaxLaw.IndividualRules
import TaxLaw.RecoveryGrants

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactRecoveryInput where
  | readCA_17131_10 («input» : Bool × TaxLaw.Date)
  | readCA_17131_11 («input» : Nat × Nat)
  | readCA_17158_4 («input» : Nat × Nat)
  deriving Repr, ToJson, FromJson

inductive EnactRecoveryValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactRecoveryPlan : EnactRecoveryInput → Plan EnactRecoveryValue
  | .readCA_17131_10 x =>
    ⟨"17131.10",[SingleDecisionsLaw.singleArticle Recovery.sanBruno.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17131_11 x =>
    ⟨"17131.11",[SingleDecisionsLaw.singleArticle Recovery.eastPalestine.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17158_4 x =>
    ⟨"17158.4",[SingleDecisionsLaw.singleArticle Recovery.coalPower.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactRecoveryRule := readPlan enactRecoveryPlan
theorem enactRecovery_cases (k : String) (x : EnactRecoveryInput) (v : Judgments EnactRecoveryValue) :
    resolve (enactRecoveryRule k) x = some v ↔ permits (enactRecoveryRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
