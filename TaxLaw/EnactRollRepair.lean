import TaxLaw.StatuteResult
import TaxLaw.AssessmentError
import TaxLaw.ExemptAcquisition
import TaxLaw.WrongProperty

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactRollRepairInput where
  | readCA_4801 («sameMannerAndTime» : Bool)
  | readCA_4802 («civilAdviserToSupervisors» : Bool)
  | readCA_4834 («inScope» : Bool)
  | readCA_4912 («input» : Bool × Bool × Bool)
  | readCA_4915 («input» : Nat × Nat)
  | readCA_4916 («input» : Nat × Nat)
  | readCA_4921 («input» : Bool × Bool × Bool)
  | readCA_4924 («input» : Nat × Nat)
  | readCA_4925 («input» : Nat × Nat)
  | readCA_5088 («power3691» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactRollRepairValue where
  | test (value : SourceReading.Decision (Bool))
  | instruction (value : SourceReading.Decision (String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactRollRepairPlan : EnactRollRepairInput → Plan EnactRollRepairValue
  | .readCA_4801 x =>
    ⟨"4801",[SingleDecisionsLaw.singleArticle RollRepair.includeAssessment.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4802 x =>
    ⟨"4802",[SingleDecisionsLaw.singleArticle RollRepair.legalAdviser.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4834 x =>
    ⟨"4834",[SingleDecisionsLaw.singleArticle RollRepair.correctionOfficer.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4912 x =>
    ⟨"4912",[SingleDecisionsLaw.singleArticle RollRepair.voucher0.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4915 x =>
    ⟨"4915",[SingleDecisionsLaw.singleArticle RollRepair.makeGood0.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4916 x =>
    ⟨"4916",[SingleDecisionsLaw.singleArticle RollRepair.refundExtra0.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4921 x =>
    ⟨"4921",[SingleDecisionsLaw.singleArticle RollRepair.voucher1.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4924 x =>
    ⟨"4924",[SingleDecisionsLaw.singleArticle RollRepair.makeGood1.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_4925 x =>
    ⟨"4925",[SingleDecisionsLaw.singleArticle RollRepair.refundExtra1.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_5088 x =>
    ⟨"5088",[SingleDecisionsLaw.singleArticle RollRepair.forbid.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactRollRepairRule := readPlan enactRollRepairPlan
theorem enactRollRepair_cases (k : String) (x : EnactRollRepairInput) (v : Judgments EnactRollRepairValue) :
    resolve (enactRollRepairRule k) x = some v ↔ permits (enactRollRepairRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
