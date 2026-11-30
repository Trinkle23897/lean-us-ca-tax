import TaxLaw.StatuteResult
import TaxLaw.BaseYear
import TaxLaw.IndividualRules
import TaxLaw.RepairAndPay
import TaxLaw.SupplementFunds
import TaxLaw.SupplementNotice
import TaxLaw.SupplementScope

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactSuppInput where
  | readCA_75_18 («input» : TaxLaw.Date × Nat × TaxLaw.BaseYear.Annual)
  | readCA_75_2 («input» : California.Date)
  | readCA_75_3 («input» : California.Date)
  | readCA_75_42 («input» : Bool × Int)
  | readCA_75_4 («input» : Nat × Nat)
  | readCA_75_50 («input» : Bool × Nat)
  | readCA_75_6 («input» : California.Date)
  | readCA_75_80 («input» : TaxLaw.Date × TaxLaw.Supp.Subject)
  | readCA_75_8 («input» : TaxLaw.Supp.Subject × TaxLaw.Date × Nat)
  | readCA_75_9 («input» : Nat × Nat × Option Nat)
  deriving Repr, ToJson, FromJson

inductive EnactSuppValue where
  | outCA_75_18 (value : SourceReading.Decision (California.Date × Option Nat))
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outCA_75_42 (value : SourceReading.Decision (List String × Int))
  | outCA_75_50 (value : SourceReading.Decision (String × Nat))
  | outCA_75_6 (value : SourceReading.Decision (California.Date × California.Date))
  | test (value : SourceReading.Decision (Bool))
  | outCA_75_8 (value : SourceReading.Decision (TaxLaw.Date × Nat))
  deriving Repr, ToJson, DecidableEq

def enactSuppPlan : EnactSuppInput → Plan EnactSuppValue
  | .readCA_75_18 x =>
    ⟨"75.18",[SingleDecisionsLaw.singleArticle Supp.inflation.rule .outCA_75_18
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_75_2 x =>
    ⟨"75.2",[SingleDecisionsLaw.singleArticle Supp.currentRoll.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_75_3 x =>
    ⟨"75.3",[SingleDecisionsLaw.singleArticle Supp.nextRoll.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_75_42 x =>
    ⟨"75.42",[SingleDecisionsLaw.singleArticle Supp.register.rule .outCA_75_42
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_75_4 x =>
    ⟨"75.4",[SingleDecisionsLaw.singleArticle Supp.currentRate.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_75_50 x =>
    ⟨"75.50",[SingleDecisionsLaw.singleArticle Supp.toCollector.rule .outCA_75_50
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_75_6 x =>
    ⟨"75.6",[SingleDecisionsLaw.singleArticle Supp.boundary.rule .outCA_75_6
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_75_80 x =>
    ⟨"75.80",[SingleDecisionsLaw.singleArticle Supp.inception.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_75_8 x =>
    ⟨"75.8",[SingleDecisionsLaw.singleArticle Supp.newValue.rule .outCA_75_8
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_75_9 x =>
    ⟨"75.9",[SingleDecisionsLaw.singleArticle Supp.carried.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactSuppRule := readPlan enactSuppPlan
theorem enactSupp_cases (k : String) (x : EnactSuppInput) (v : Judgments EnactSuppValue) :
    resolve (enactSuppRule k) x = some v ↔ permits (enactSuppRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
