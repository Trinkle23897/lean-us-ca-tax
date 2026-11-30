import TaxLaw.StatuteFormats
import TaxLaw.AssessmentJudgment

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactUnsecuredBooksInput where
  | readCA_3103 («input» : TaxLaw.UnsecuredBooks.Judgment)
  | readCA_3104 («additionalPenalty» : Nat) («interest» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactUnsecuredBooksValue where
  | outCA_3103 (value : SourceReading.Decision (Except String TaxLaw.UnsecuredBooks.LienView))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactUnsecuredBooksPlan : EnactUnsecuredBooksInput → Plan EnactUnsecuredBooksValue
  | .readCA_3103 x =>
    ⟨"3103",[SingleDecisionsLaw.singleArticle UnsecuredBooks.recordedEffect.rule .outCA_3103
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_3104 x1 x2 =>
    ⟨"3104",[SingleDecisionsLaw.singleArticle UnsecuredBooks.substituteForInterest.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩

def enactUnsecuredBooksRule := readPlan enactUnsecuredBooksPlan
theorem enactUnsecuredBooks_cases (k : String) (x : EnactUnsecuredBooksInput) (v : Judgments EnactUnsecuredBooksValue) :
    resolve (enactUnsecuredBooksRule k) x = some v ↔ permits (enactUnsecuredBooksRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
