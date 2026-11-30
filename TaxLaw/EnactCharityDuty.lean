import TaxLaw.StatuteFormats
import TaxLaw.FoundationSpending

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactCharityDutyInput where
  | readUS_4959 («input» : List TaxLaw.CharityDuty.Hospital)
  deriving Repr, ToJson, FromJson

inductive EnactCharityDutyValue where
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactCharityDutyPlan : EnactCharityDutyInput → Plan EnactCharityDutyValue
  | .readUS_4959 x =>
    ⟨"US:4959",[SingleDecisionsLaw.singleArticle CharityDuty.assessmentFailure.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactCharityDutyRule := readPlan enactCharityDutyPlan
theorem enactCharityDuty_cases (k : String) (x : EnactCharityDutyInput) (v : Judgments EnactCharityDutyValue) :
    resolve (enactCharityDutyRule k) x = some v ↔ permits (enactCharityDutyRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
