import TaxLaw.StatuteFormats
import TaxLaw.EducationFunds
import TaxLaw.ElectedCharity
import TaxLaw.ExemptKinds
import TaxLaw.ExemptRecognition
import TaxLaw.ProhibitedPlan
import TaxLaw.UnrelatedIncome

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactTaxExemptInput where
  | readCA_17677 («input» : TaxLaw.TaxExempt.FundDisclosure)
  | readCA_23701y («input» : Bool × TaxLaw.TaxExempt.Levy)
  | readCA_23704_3 («input» : Bool × Bool)
  | readCA_23706 («input» : Bool × Nat)
  | readCA_23710 («input» : Bool × Bool)
  | readUS_515 («input» : Nat × Nat)
  | readUS_526 («input» : TaxLaw.TaxExempt.Mutual)
  deriving Repr, ToJson, FromJson

inductive EnactTaxExemptValue where
  | test (value : SourceReading.Decision (Bool))
  | outCA_23704_3 (value : SourceReading.Decision (String × Bool × String))
  | instruction (value : SourceReading.Decision (String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactTaxExemptPlan : EnactTaxExemptInput → Plan EnactTaxExemptValue
  | .readCA_17677 x =>
    ⟨"17677",[SingleDecisionsLaw.singleArticle TaxExempt.trustDeclaration.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23701y x =>
    ⟨"23701y",[SingleDecisionsLaw.singleArticle TaxExempt.financialUnion.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23704_3 x =>
    ⟨"23704.3",[SingleDecisionsLaw.singleArticle TaxExempt.providers.rule .outCA_23704_3
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23706 x =>
    ⟨"23706",[SingleDecisionsLaw.singleArticle TaxExempt.instrumentality.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_23710 x =>
    ⟨"23710",[SingleDecisionsLaw.singleArticle TaxExempt.playBingo.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_515 x =>
    ⟨"US:515",[SingleDecisionsLaw.singleArticle TaxExempt.foreignOffset.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_526 x =>
    ⟨"US:526",[SingleDecisionsLaw.singleArticle TaxExempt.shipowners.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactTaxExemptRule := readPlan enactTaxExemptPlan
theorem enactTaxExempt_cases (k : String) (x : EnactTaxExemptInput) (v : Judgments EnactTaxExemptValue) :
    resolve (enactTaxExemptRule k) x = some v ↔ permits (enactTaxExemptRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
