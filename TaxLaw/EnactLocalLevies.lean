import TaxLaw.StatuteResult
import TaxLaw.LocalWheels
import TaxLaw.TransferInstruments

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactLocalLeviesInput where
  | readCA_11102 («inScope» : Bool)
  | readCA_11160 («inCityAndCountySF» : Bool)
  | readCA_11901 («inScope» : Bool)
  | readCA_11903 («inScope» : Bool)
  | readCA_11921 («writtenSecuresDebt» : Bool)
  | readCA_11926 («x» : TaxLaw.LocalLevies.Foreclosure) («value» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactLocalLeviesValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_11926 (value : SourceReading.Decision (Option Nat))
  deriving Repr, ToJson, DecidableEq

def enactLocalLeviesPlan : EnactLocalLeviesInput → Plan EnactLocalLeviesValue
  | .readCA_11102 x =>
    ⟨"11102",[SingleDecisionsLaw.singleArticle LocalLevies.department_11102.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_11160 x =>
    ⟨"11160",[SingleDecisionsLaw.singleArticle LocalLevies.situs_11160.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_11901 x =>
    ⟨"11901",[SingleDecisionsLaw.singleArticle LocalLevies.act_11901.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_11903 x =>
    ⟨"11903",[SingleDecisionsLaw.singleArticle LocalLevies.recorder_11903.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_11921 x =>
    ⟨"11921",[SingleDecisionsLaw.singleArticle LocalLevies.security_11921.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_11926 x1 x2 =>
    ⟨"11926",[SingleDecisionsLaw.singleArticle LocalLevies.debt_11926.rule .outCA_11926
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactLocalLeviesRule := readPlan enactLocalLeviesPlan
theorem enactLocalLevies_cases (k : String) (x : EnactLocalLeviesInput) (v : Judgments EnactLocalLeviesValue) :
    resolve (enactLocalLeviesRule k) x = some v ↔ permits (enactLocalLeviesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
