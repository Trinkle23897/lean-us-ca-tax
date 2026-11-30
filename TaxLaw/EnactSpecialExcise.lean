import TaxLaw.StatuteFormats
import TaxLaw.AuthorizedWager
import TaxLaw.PassageTax
import TaxLaw.TaxableGoods
import TaxLaw.VehicleUse

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactSpecialExciseInput where
  | readUS_4219 («rightAcquiredByOperationOfLawOrNontaxableTransfer» : Bool) («sold» : Bool)
  | readUS_4291 («collectsTaxablePayment» : Bool) («4263a» : Bool)
  | readUS_4293 («section» : Nat) («listedCharge» : Bool) («exclusiveUSUse» : Bool) («officialFinding» : Bool)
  | readUS_4413 («input» : Nat)
  | readUS_4073 («input» : TaxLaw.SpecialExcise.Tire)
  | readUS_4227 («input» : Nat)
  | readUS_4405 («input» : Nat)
  | readUS_4414 («input» : Nat)
  deriving Repr, ToJson, FromJson

inductive EnactSpecialExciseValue where
  | instruction (value : SourceReading.Decision (String))
  | outUS_4413 (value : SourceReading.Decision (Option String))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactSpecialExcisePlan : EnactSpecialExciseInput → Plan EnactSpecialExciseValue
  | .readUS_4219 x1 x2 =>
    ⟨"US:4219",[SingleDecisionsLaw.singleArticle SpecialExcise.succeedingSales.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_4291 x1 x2 =>
    ⟨"US:4291",[SingleDecisionsLaw.singleArticle SpecialExcise.chargedToPayor.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_4293 x1 x2 x3 x4 =>
    ⟨"US:4293",[SingleDecisionsLaw.singleArticle SpecialExcise.federalExemption.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readUS_4413 x =>
    ⟨"US:4413",[SingleDecisionsLaw.singleArticle SpecialExcise.occupationalRules.rule .outUS_4413
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_4073 x =>
    ⟨"US:4073",[SingleDecisionsLaw.singleArticle SpecialExcise.servicesOnly.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_4227 x =>
    ⟨"US:4227",[SingleDecisionsLaw.singleArticle SpecialExcise.governmentUse.rule .outUS_4413
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_4405 x =>
    ⟨"US:4405",[SingleDecisionsLaw.singleArticle SpecialExcise.processWager.rule .outUS_4413
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_4414 x =>
    ⟨"US:4414",[SingleDecisionsLaw.singleArticle SpecialExcise.occupationalPenalties.rule .outUS_4413
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactSpecialExciseRule := readPlan enactSpecialExcisePlan
theorem enactSpecialExcise_cases (k : String) (x : EnactSpecialExciseInput) (v : Judgments EnactSpecialExciseValue) :
    resolve (enactSpecialExciseRule k) x = some v ↔ permits (enactSpecialExciseRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
