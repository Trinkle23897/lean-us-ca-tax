import TaxLaw.StatuteFormats
import TaxLaw.CollectionNotice
import TaxLaw.LevyProceeds
import TaxLaw.UnpaidCollateral

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactDueProcessInput where
  | readCA_19235 («input» : TaxLaw.DueProcess.Costs)
  | readUS_6313 («input» : Nat × Nat)
  | readUS_6315 («input» : Nat × Nat × Nat)
  | readUS_6317 («input» : Nat × Nat × Nat)
  | readUS_6321 («input» : TaxLaw.DueProcess.Attachment)
  | readUS_6322 («input» : TaxLaw.DueProcess.Attachment)
  | readUS_6333 («levyMadeOrImminent» : Bool) («controlledRelevantBooks» : Bool) («demand» : Bool)
  | readUS_6341 («expensesDeterminedBySecretary» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactDueProcessValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  | outUS_6321 (value : SourceReading.Decision (Nat × String))
  | outUS_6322 (value : SourceReading.Decision (TaxLaw.Date))
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactDueProcessPlan : EnactDueProcessInput → Plan EnactDueProcessValue
  | .readCA_19235 x =>
    ⟨"19235",[SingleDecisionsLaw.singleArticle DueProcess.extraCosts.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6313 x =>
    ⟨"US:6313",[SingleDecisionsLaw.singleArticle DueProcess.fractions.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6315 x =>
    ⟨"US:6315",[SingleDecisionsLaw.singleArticle DueProcess.incomeInstallment.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6317 x =>
    ⟨"US:6317",[SingleDecisionsLaw.singleArticle DueProcess.unemployment.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6321 x =>
    ⟨"US:6321",[SingleDecisionsLaw.singleArticle DueProcess.liabilityInterest.rule .outUS_6321
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6322 x =>
    ⟨"US:6322",[SingleDecisionsLaw.singleArticle DueProcess.timingOfLien.rule .outUS_6322
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_6333 x1 x2 x3 =>
    ⟨"US:6333",[SingleDecisionsLaw.singleArticle DueProcess.produceBooks.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_6341 x =>
    ⟨"US:6341",[SingleDecisionsLaw.singleArticle DueProcess.allowance.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactDueProcessRule := readPlan enactDueProcessPlan
theorem enactDueProcess_cases (k : String) (x : EnactDueProcessInput) (v : Judgments EnactDueProcessValue) :
    resolve (enactDueProcessRule k) x = some v ↔ permits (enactDueProcessRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
