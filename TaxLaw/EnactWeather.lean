import TaxLaw.StatuteFormats
import TaxLaw.GrantRecovery
import TaxLaw.HistoricalGrants
import TaxLaw.PastCounty
import TaxLaw.PastOwner

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactWeatherInput where
  | readCA_182_5 («input» : Bool × Nat)
  | readCA_184 («input» : Bool × Nat)
  | readCA_187_5 («input» : Bool × Nat × Nat)
  | readCA_187 («input» : Bool × Nat × Nat)
  | readCA_188_5 («input» : Unit)
  | readCA_188 («input» : Unit)
  | readCA_190 («input» : Unit)
  | readCA_191 («input» : TaxLaw.Weather.Supplemental)
  | readCA_196_93_RTC196_93_199533 («input» : TaxLaw.Weather.Reconcile)
  | readCA_196_93_RTC196_93_199543 («input» : TaxLaw.Weather.Reconcile)
  | readCA_196_93_RTC196_93_199553 («input» : TaxLaw.Weather.Reconcile)
  | readCA_197_2 («input» : Bool × Nat)
  | readCA_197_3 («input» : Bool × Nat)
  | readCA_197_4 («input» : Bool × Nat)
  | readCA_197_5 («input» : Bool × Nat × Nat)
  | readCA_197_6 («input» : Bool × Nat × Nat)
  | readCA_197_8 («input» : Unit)
  | readCA_197_9 («input» : TaxLaw.Weather.Supplemental)
  | readCA_198 («input» : Unit)
  deriving Repr, ToJson, FromJson

inductive EnactWeatherValue where
  | outCA_182_5 (value : SourceReading.Decision (Nat × Nat × String))
  | outCA_184 (value : SourceReading.Decision (Nat × Option Nat × String))
  | outCA_187_5 (value : SourceReading.Decision (Nat × Int × Option Nat))
  | outCA_188_5 (value : SourceReading.Decision (String × String))
  | instruction (value : SourceReading.Decision (String))
  | outCA_191 (value : SourceReading.Decision (TaxLaw.Date))
  | outCA_196_93_RTC196_93_199533 (value : SourceReading.Decision (Nat × Bool × Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def enactWeatherPlan : EnactWeatherInput → Plan EnactWeatherValue
  | .readCA_182_5 x =>
    ⟨"182.5",[SingleDecisionsLaw.singleArticle Weather.supplementary86.rule .outCA_182_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_184 x =>
    ⟨"184",[SingleDecisionsLaw.singleArticle Weather.after182_5.rule .outCA_184
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_187_5 x =>
    ⟨"187.5",[SingleDecisionsLaw.singleArticle Weather.recover86Added.rule .outCA_187_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_187 x =>
    ⟨"187",[SingleDecisionsLaw.singleArticle Weather.recover86.rule .outCA_187_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_188_5 x =>
    ⟨"188.5",[SingleDecisionsLaw.singleArticle Weather.standards86.rule .outCA_188_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_188 x =>
    ⟨"188",[SingleDecisionsLaw.singleArticle Weather.audit86.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_190 x =>
    ⟨"190",[SingleDecisionsLaw.singleArticle Weather.purpose86.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_191 x =>
    ⟨"191",[SingleDecisionsLaw.singleArticle Weather.extra86.rule .outCA_191
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_196_93_RTC196_93_199533 x =>
    ⟨"CA:196.93@RTC196.93.199533",[SingleDecisionsLaw.singleArticle Weather.record196_9333.rule .outCA_196_93_RTC196_93_199533
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_196_93_RTC196_93_199543 x =>
    ⟨"CA:196.93@RTC196.93.199543",[SingleDecisionsLaw.singleArticle Weather.record196_9343.rule .outCA_196_93_RTC196_93_199533
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_196_93_RTC196_93_199553 x =>
    ⟨"CA:196.93@RTC196.93.199553",[SingleDecisionsLaw.singleArticle Weather.record196_9353.rule .outCA_196_93_RTC196_93_199533
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_197_2 x =>
    ⟨"197.2",[SingleDecisionsLaw.singleArticle Weather.firstInstalment89.rule .outCA_182_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_197_3 x =>
    ⟨"197.3",[SingleDecisionsLaw.singleArticle Weather.supplementary89.rule .outCA_182_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_197_4 x =>
    ⟨"197.4",[SingleDecisionsLaw.singleArticle Weather.after197_2.rule .outCA_184
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_197_5 x =>
    ⟨"197.5",[SingleDecisionsLaw.singleArticle Weather.recover89.rule .outCA_187_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_197_6 x =>
    ⟨"197.6",[SingleDecisionsLaw.singleArticle Weather.recover89Added.rule .outCA_187_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_197_8 x =>
    ⟨"197.8",[SingleDecisionsLaw.singleArticle Weather.audit89.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_197_9 x =>
    ⟨"197.9",[SingleDecisionsLaw.singleArticle Weather.extra89.rule .outCA_191
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_198 x =>
    ⟨"198",[SingleDecisionsLaw.singleArticle Weather.standards89.rule .outCA_188_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactWeatherRule := readPlan enactWeatherPlan
theorem enactWeather_cases (k : String) (x : EnactWeatherInput) (v : Judgments EnactWeatherValue) :
    resolve (enactWeatherRule k) x = some v ↔ permits (enactWeatherRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
