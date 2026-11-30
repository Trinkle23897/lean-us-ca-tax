import TaxLaw.StatuteResult
import TaxLaw.MultiCounty
import TaxLaw.SchoolExceptions

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactAllotInput where
  | readCA_100_01 («input» : Nat × Bool)
  | readCA_100_3_RTC100_3_199411673 («santaCruzAndFiscal» : Bool × Nat)
  | readCA_100_3_RTC100_3_19976351 («santaCruzYearActiveAgreement» : Bool × Nat × Bool)
  | readCA_97_38 («county» : String) («y» : Nat) («allEntireCollegesExcess» : Bool) («unusedField4» : Nat) («unusedField5» : Nat) («total» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactAllotValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_97_38 (value : SourceReading.Decision (Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def enactAllotPlan : EnactAllotInput → Plan EnactAllotValue
  | .readCA_100_01 x =>
    ⟨"100.01",[SingleDecisionsLaw.singleArticle Allot.interests.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_100_3_RTC100_3_199411673 x =>
    ⟨"CA:100.3@RTC100.3.199411673",[SingleDecisionsLaw.singleArticle Allot.priorCruz.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_100_3_RTC100_3_19976351 x =>
    ⟨"CA:100.3@RTC100.3.19976351",[SingleDecisionsLaw.singleArticle Allot.renewCruz.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_97_38 x1 x2 x3 x4 x5 x6 =>
    ⟨"97.38",[SingleDecisionsLaw.singleArticle Allot.excessFunds.rule .outCA_97_38
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4,x5,x6))]⟩

def enactAllotRule := readPlan enactAllotPlan
theorem enactAllot_cases (k : String) (x : EnactAllotInput) (v : Judgments EnactAllotValue) :
    resolve (enactAllotRule k) x = some v ↔ permits (enactAllotRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
