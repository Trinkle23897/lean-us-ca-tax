import TaxLaw.StatuteFormats
import TaxLaw.IndividualRules
import TaxLaw.InterestOnTax
import TaxLaw.RevisedStateCredit

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactReciprocalInput where
  | readCA_18007 («input» : TaxLaw.Reciprocal.Recovery)
  | readCA_18008 («input» : TaxLaw.Reciprocal.Recovery)
  | readCA_18009 («input» : Nat × TaxLaw.Date × TaxLaw.Date)
  deriving Repr, ToJson, FromJson

inductive EnactReciprocalValue where
  | instruction (value : SourceReading.Decision (String))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactReciprocalPlan : EnactReciprocalInput → Plan EnactReciprocalValue
  | .readCA_18007 x =>
    ⟨"18007",[SingleDecisionsLaw.singleArticle Reciprocal.reportNow.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_18008 x =>
    ⟨"18008",[SingleDecisionsLaw.singleArticle Reciprocal.due.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_18009 x =>
    ⟨"18009",[SingleDecisionsLaw.singleArticle Reciprocal.interest.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactReciprocalRule := readPlan enactReciprocalPlan
theorem enactReciprocal_cases (k : String) (x : EnactReciprocalInput) (v : Judgments EnactReciprocalValue) :
    resolve (enactReciprocalRule k) x = some v ↔ permits (enactReciprocalRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
