import TaxLaw.StatuteFormats
import TaxLaw.CommunityExclusions

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactRedressInput where
  | readCA_17135 («input» : TaxLaw.Redress.Automobile)
  deriving Repr, ToJson, FromJson

inductive EnactRedressValue where
  | outCA_17135 (value : SourceReading.Decision (Nat × Nat))
  deriving Repr, ToJson, DecidableEq

def enactRedressPlan : EnactRedressInput → Plan EnactRedressValue
  | .readCA_17135 x =>
    ⟨"17135",[SingleDecisionsLaw.singleArticle Redress.officerCar.rule .outCA_17135
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactRedressRule := readPlan enactRedressPlan
theorem enactRedress_cases (k : String) (x : EnactRedressInput) (v : Judgments EnactRedressValue) :
    resolve (enactRedressRule k) x = some v ↔ permits (enactRedressRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
