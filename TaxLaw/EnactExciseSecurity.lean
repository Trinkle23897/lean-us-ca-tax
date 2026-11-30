import TaxLaw.StatuteResult
import TaxLaw.DifferentLiens
import TaxLaw.ExciseActions
import TaxLaw.PurchaserExposure
import TaxLaw.SecurityRelease
import TaxLaw.SuccessorSale

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactExciseSecurityInput where
  | readCA_11521 («businessTransferred» : Bool) («x» : TaxLaw.Merchants.Succession)
  | readCA_38515 («input» : Bool × Bool × Bool)
  | readCA_38561 («input» : Bool × TaxLaw.Merchants.Succession)
  | readCA_38571 («input» : List Nat)
  | readCA_40145 («ordinaryService» : Bool)
  | readCA_41119 («input» : Bool × Bool × Bool)
  | readCA_46451 («businessTransferred» : Bool) («x» : TaxLaw.Merchants.Succession)
  | readCA_60471 («input» : Bool × TaxLaw.Merchants.Succession)
  | readCA_7959 («acquired» : Bool) («notified» : Bool) («a» : TaxLaw.ExciseSecurity.Amounts) («value» : Nat)
  | readCA_9021 («input» : Bool × TaxLaw.Merchants.Succession)
  deriving Repr, ToJson, FromJson

inductive EnactExciseSecurityValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | test (value : SourceReading.Decision (Bool))
  | outCA_38571 (value : SourceReading.Decision (Nat × String))
  deriving Repr, ToJson, DecidableEq

def enactExciseSecurityPlan : EnactExciseSecurityInput → Plan EnactExciseSecurityValue
  | .readCA_11521 x1 x2 =>
    ⟨"11521",[SingleDecisionsLaw.singleArticle ExciseSecurity.retain_11521.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_38515 x =>
    ⟨"38515",[SingleDecisionsLaw.singleArticle ExciseSecurity.service_38515.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_38561 x =>
    ⟨"38561",[SingleDecisionsLaw.singleArticle ExciseSecurity.retain_38561.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_38571 x =>
    ⟨"38571",[SingleDecisionsLaw.singleArticle ExciseSecurity.record_38571.rule .outCA_38571
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_40145 x =>
    ⟨"40145",[SingleDecisionsLaw.singleArticle ExciseSecurity.service_40145.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_41119 x =>
    ⟨"41119",[SingleDecisionsLaw.singleArticle ExciseSecurity.service_41119.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_46451 x1 x2 =>
    ⟨"46451",[SingleDecisionsLaw.singleArticle ExciseSecurity.retain_46451.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_60471 x =>
    ⟨"60471",[SingleDecisionsLaw.singleArticle ExciseSecurity.retain_60471.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_7959 x1 x2 x3 x4 =>
    ⟨"7959",[SingleDecisionsLaw.singleArticle ExciseSecurity.motorBuyer_7959.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_9021 x =>
    ⟨"9021",[SingleDecisionsLaw.singleArticle ExciseSecurity.retain_9021.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactExciseSecurityRule := readPlan enactExciseSecurityPlan
theorem enactExciseSecurity_cases (k : String) (x : EnactExciseSecurityInput) (v : Judgments EnactExciseSecurityValue) :
    resolve (enactExciseSecurityRule k) x = some v ↔ permits (enactExciseSecurityRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
