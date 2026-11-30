import TaxLaw.StatuteResult
import TaxLaw.FundsFromRetail

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactRetailExciseInput where
  | readCA_34017 («inScope» : Bool)
  | readCA_34019_5 («dhcsContract» : Bool) («implementsF1» : Bool)
  | readCA_34020 («inScope» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactRetailExciseValue where
  | instruction (value : SourceReading.Decision (String))
  | outCA_34019_5 (value : SourceReading.Decision (Option (List Nat × Bool × Bool)))
  deriving Repr, ToJson, DecidableEq

def enactRetailExcisePlan : EnactRetailExciseInput → Plan EnactRetailExciseValue
  | .readCA_34017 x =>
    ⟨"34017",[SingleDecisionsLaw.singleArticle RetailExcise.report_34017.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_34019_5 x1 x2 =>
    ⟨"34019.5",[SingleDecisionsLaw.singleArticle RetailExcise.outsourcing_34019_5.rule .outCA_34019_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_34020 x =>
    ⟨"34020",[SingleDecisionsLaw.singleArticle RetailExcise.audit_34020.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactRetailExciseRule := readPlan enactRetailExcisePlan
theorem enactRetailExcise_cases (k : String) (x : EnactRetailExciseInput) (v : Judgments EnactRetailExciseValue) :
    resolve (enactRetailExciseRule k) x = some v ↔ permits (enactRetailExciseRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
