import TaxLaw.StatuteResult
import TaxLaw.FuelEnforcement
import TaxLaw.FuelRecords
import TaxLaw.IndividualRules
import TaxLaw.RegionalFuel
import TaxLaw.UnitOrFlat

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactFuelSaleFromCA_9258Input where
  | readCA_9258 («day» : TaxLaw.Date) («equipsOrTransfers» : Bool) («fuel» : TaxLaw.FuelSale.Power)
  | readCA_9354_5 («violation» : Bool) («intent» : Bool) («approval» : Bool) («rolling» : Nat)
  | readCA_9504 («input» : Bool)
  | readCA_9507 («authorizedByCaliforniaArticleXIX» : Bool)
  deriving Repr, ToJson, FromJson

inductive EnactFuelSaleFromCA_9258Value where
  | outCA_9258 (value : SourceReading.Decision (Option California.Date))
  | outCA_9354_5 (value : SourceReading.Decision (Option (Nat × Nat × List Nat)))
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  deriving Repr, ToJson, DecidableEq

def enactFuelSaleFromCA_9258Plan : EnactFuelSaleFromCA_9258Input → Plan EnactFuelSaleFromCA_9258Value
  | .readCA_9258 x1 x2 x3 =>
    ⟨"9258",[SingleDecisionsLaw.singleArticle FuelSale.conversion_9258.rule .outCA_9258
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_9354_5 x1 x2 x3 x4 =>
    ⟨"9354.5",[SingleDecisionsLaw.singleArticle FuelSale.aggravated_9354_5.rule .outCA_9354_5
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3,x4))]⟩
  | .readCA_9504 x =>
    ⟨"9504",[SingleDecisionsLaw.singleArticle FuelSale.rules_9504.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_9507 x =>
    ⟨"9507",[SingleDecisionsLaw.singleArticle FuelSale.spend_9507.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactFuelSaleFromCA_9258Rule := readPlan enactFuelSaleFromCA_9258Plan
theorem enactFuelSaleFromCA_9258_cases (k : String) (x : EnactFuelSaleFromCA_9258Input) (v : Judgments EnactFuelSaleFromCA_9258Value) :
    resolve (enactFuelSaleFromCA_9258Rule k) x = some v ↔ permits (enactFuelSaleFromCA_9258Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
