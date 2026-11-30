import TaxLaw.StatuteFormats
import TaxLaw.SourceDeductions

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactSourcedInput where
  | readCA_17301_4 («input» : TaxLaw.Sourced.Columns)
  | readCA_17301_5 («input» : TaxLaw.Sourced.Columns)
  | readCA_17301 («input» : California.Residence)
  | readCA_17304 («input» : TaxLaw.Sourced.Columns × Nat)
  | readCA_17306 («input» : TaxLaw.Sourced.Columns)
  deriving Repr, ToJson, FromJson

inductive EnactSourcedValue where
  | signedAmountOrCount (value : SourceReading.Decision (Int))
  | instruction (value : SourceReading.Decision (String))
  deriving Repr, ToJson, DecidableEq

def enactSourcedPlan : EnactSourcedInput → Plan EnactSourcedValue
  | .readCA_17301_4 x =>
    ⟨"17301.4",[SingleDecisionsLaw.singleArticle Sourced.everywhere.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17301_5 x =>
    ⟨"17301.5",[SingleDecisionsLaw.singleArticle Sourced.allTaxable.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17301 x =>
    ⟨"17301",[SingleDecisionsLaw.singleArticle Sourced.scope.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17304 x =>
    ⟨"17304",[SingleDecisionsLaw.singleArticle Sourced.general.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_17306 x =>
    ⟨"17306",[SingleDecisionsLaw.singleArticle Sourced.agiLimit.rule .signedAmountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactSourcedRule := readPlan enactSourcedPlan
theorem enactSourced_cases (k : String) (x : EnactSourcedInput) (v : Judgments EnactSourcedValue) :
    resolve (enactSourcedRule k) x = some v ↔ permits (enactSourcedRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
