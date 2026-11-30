import TaxLaw.StatuteFormats
import TaxLaw.IndividualRules
import TaxLaw.RailDates
import TaxLaw.RailReassessment
import TaxLaw.RailRoll

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactRailcarsInput where
  | readCA_11201 («inScope» : Bool)
  | readCA_11251 («x» : TaxLaw.Railcars.Car) («intoOutOrThrough» : Bool)
  | readCA_11293 («sameClass» : List TaxLaw.Railcars.Presence) («days» : Nat) («valuePerCar» : Nat)
  | readCA_11401 («input» : TaxLaw.Railcars.RailYear)
  | readCA_11404 («x» : TaxLaw.Railcars.Calendar) («amountRateTaxAndDemand» : Bool)
  | readCA_11405 («x» : TaxLaw.Railcars.Calendar) («paid» : TaxLaw.Date) («tax» : Nat)
  | readCA_11406 («otherwiseValidAndDue» : Bool) («noticeFailed» : Bool)
  | readCA_11701 («inScope» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactRailcarsValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_11293 (value : SourceReading.Decision (Option (Nat × Nat)))
  | outCA_11401 (value : SourceReading.Decision (Except String TaxLaw.Railcars.RailBill))
  | outCA_11404 (value : SourceReading.Decision (TaxLaw.Date × TaxLaw.Date × Bool))
  | outCA_11405 (value : SourceReading.Decision (Option (Nat × TaxLaw.Date × TaxLaw.Date)))
  deriving Repr, ToJson, DecidableEq

def enactRailcarsPlan : EnactRailcarsInput → Plan EnactRailcarsValue
  | .readCA_11201 x =>
    ⟨"11201",[SingleDecisionsLaw.singleArticle Railcars.name_11201.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_11251 x1 x2 =>
    ⟨"11251",[SingleDecisionsLaw.singleArticle Railcars.liability_11251.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_11293 x1 x2 x3 =>
    ⟨"11293",[SingleDecisionsLaw.singleArticle Railcars.average_11293.rule .outCA_11293
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_11401 x =>
    ⟨"11401",[SingleDecisionsLaw.singleArticle Railcars.taxRoll_11401.rule .outCA_11401
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_11404 x1 x2 =>
    ⟨"11404",[SingleDecisionsLaw.singleArticle Railcars.demand_11404.rule .outCA_11404
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_11405 x1 x2 x3 =>
    ⟨"11405",[SingleDecisionsLaw.singleArticle Railcars.latePayment_11405.rule .outCA_11405
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_11406 x1 x2 =>
    ⟨"11406",[SingleDecisionsLaw.singleArticle Railcars.noticeMissing_11406.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_11701 x =>
    ⟨"11701",[SingleDecisionsLaw.singleArticle Railcars.generalFund_11701.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactRailcarsRule := readPlan enactRailcarsPlan
theorem enactRailcars_cases (k : String) (x : EnactRailcarsInput) (v : Judgments EnactRailcarsValue) :
    resolve (enactRailcarsRule k) x = some v ↔ permits (enactRailcarsRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
