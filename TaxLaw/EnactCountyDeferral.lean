import TaxLaw.StatuteResult
import TaxLaw.DeferredHousehold

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactCountyDeferralInput where
  | readCA_20800 («inScope» : Bool)
  | readCA_20805 («elected20810» : Bool)
  | readCA_20806 («input» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactCountyDeferralValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactCountyDeferralPlan : EnactCountyDeferralInput → Plan EnactCountyDeferralValue
  | .readCA_20800 x =>
    ⟨"20800",[SingleDecisionsLaw.singleArticle CountyDeferral.title_20800.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_20805 x =>
    ⟨"20805",[SingleDecisionsLaw.singleArticle CountyDeferral.participation_20805.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_20806 x =>
    ⟨"20806",[SingleDecisionsLaw.singleArticle CountyDeferral.scope_20806.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactCountyDeferralRule := readPlan enactCountyDeferralPlan
theorem enactCountyDeferral_cases (k : String) (x : EnactCountyDeferralInput) (v : Judgments EnactCountyDeferralValue) :
    resolve (enactCountyDeferralRule k) x = some v ↔ permits (enactCountyDeferralRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
