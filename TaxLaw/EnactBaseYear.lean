import TaxLaw.StatuteFormats
import TaxLaw.BaseYear
import TaxLaw.LienDateValues

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactBaseYearInput where
  | readCA_50 («input» : TaxLaw.BaseYear.Change)
  | readCA_71 («input» : TaxLaw.BaseYear.Change)
  deriving Repr, ToJson, FromJson

inductive EnactBaseYearValue where
  | outCA_50 (value : SourceReading.Decision (TaxLaw.BaseYear.Entry))
  deriving Repr, ToJson, DecidableEq

def enactBaseYearPlan : EnactBaseYearInput → Plan EnactBaseYearValue
  | .readCA_50 x =>
    ⟨"50",[SingleDecisionsLaw.singleArticle BaseYear.enterRoll.rule .outCA_50
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_71 x =>
    ⟨"71",[SingleDecisionsLaw.singleArticle BaseYear.construction.rule .outCA_50
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactBaseYearRule := readPlan enactBaseYearPlan
theorem enactBaseYear_cases (k : String) (x : EnactBaseYearInput) (v : Judgments EnactBaseYearValue) :
    resolve (enactBaseYearRule k) x = some v ↔ permits (enactBaseYearRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
