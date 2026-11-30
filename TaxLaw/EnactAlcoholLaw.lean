import TaxLaw.StatuteFormats
import TaxLaw.BondWithdrawals
import TaxLaw.CellarTax
import TaxLaw.IndividualRules
import TaxLaw.OperationControls
import TaxLaw.WineStatus

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactAlcoholLawInput where
  | readUS_5202 («inScope» : Bool)
  | readUS_5212 («input» : TaxLaw.AlcoholLaw.Transfer)
  | readUS_5213 («cover» : TaxLaw.DrinkTaxes.Bonds) («taxPaidOrDetermined» : Bool) («qualified» : Bool)
  | readUS_5231 («inScope» : Bool)
  | readUS_5235 («input» : Bool × Bool × Bool)
  | readUS_5236 («foundUnsafeOrUnfit» : Bool) («greatLossRisk» : Bool)
  | readUS_5241 («input» : Bool × Bool × Bool)
  | readUS_5242 («inScope» : Bool)
  | readUS_5243 («input» : Bool × Bool × Bool)
  | readUS_5274 («inScope» : Bool)
  | readUS_5313 («input» : Bool × Bool × Bool)
  | readUS_5352 («inScope» : Bool)
  | readUS_5353 («input» : Bool × Bool × Bool)
  | readUS_5354 («input» : TaxLaw.AlcoholLaw.WineBond)
  | readUS_5355 («input» : TaxLaw.DrinkTaxes.Bonds)
  | readUS_5356 («inScope» : Bool)
  | readUS_5357 («inScope» : Bool)
  | readUS_5361 («input» : Bool × TaxLaw.Date × TaxLaw.Date × Bool × Bool × Nat)
  | readUS_5363 («input» : Bool × Bool × Bool)
  | readUS_5364 («input» : Bool × Bool × Bool)
  | readUS_5365 («inScope» : Bool)
  | readUS_5366 («inScope» : Bool)
  | readUS_5367 («inScope» : Bool)
  | readUS_5369 («inScope» : Bool)
  | readUS_5371 («authorizedRelief» : Nat) («tax» : Nat) («recompense» : Nat)
  | readUS_5372 («input» : Bool × Bool × Bool)
  | readUS_5381 («input» : TaxLaw.AlcoholLaw.Appraisal)
  | readUS_5391 («input» : Bool × Bool)
  deriving Repr, ToJson, FromJson

inductive EnactAlcoholLawValue where
  | instruction (value : SourceReading.Decision (String))
  | outUS_5354 (value : SourceReading.Decision (Nat × Bool))
  | test (value : SourceReading.Decision (Bool))
  | outUS_5361 (value : SourceReading.Decision (String × Nat))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactAlcoholLawPlan : EnactAlcoholLawInput → Plan EnactAlcoholLawValue
  | .readUS_5202 x =>
    ⟨"US:5202",[SingleDecisionsLaw.singleArticle AlcoholLaw.supervision.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5212 x =>
    ⟨"US:5212",[SingleDecisionsLaw.singleArticle AlcoholLaw.withinBond.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5213 x1 x2 x3 =>
    ⟨"US:5213",[SingleDecisionsLaw.singleArticle AlcoholLaw.ordinaryExit.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_5231 x =>
    ⟨"US:5231",[SingleDecisionsLaw.singleArticle AlcoholLaw.deposit.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5235 x =>
    ⟨"US:5235",[SingleDecisionsLaw.singleArticle AlcoholLaw.industrial.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5236 x1 x2 =>
    ⟨"US:5236",[SingleDecisionsLaw.singleArticle AlcoholLaw.risk.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_5241 x =>
    ⟨"US:5241",[SingleDecisionsLaw.singleArticle AlcoholLaw.processing.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5242 x =>
    ⟨"US:5242",[SingleDecisionsLaw.singleArticle AlcoholLaw.materialApproval.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5243 x =>
    ⟨"US:5243",[SingleDecisionsLaw.singleArticle AlcoholLaw.abandoned.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5274 x =>
    ⟨"US:5274",[SingleDecisionsLaw.singleArticle AlcoholLaw.enforcement.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5313 x =>
    ⟨"US:5313",[SingleDecisionsLaw.singleArticle AlcoholLaw.customsAgency.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5352 x =>
    ⟨"US:5352",[SingleDecisionsLaw.singleArticle AlcoholLaw.paidPlant.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5353 x =>
    ⟨"US:5353",[SingleDecisionsLaw.singleArticle AlcoholLaw.warehouse.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5354 x =>
    ⟨"US:5354",[SingleDecisionsLaw.singleArticle AlcoholLaw.cellarBond.rule .outUS_5354
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5355 x =>
    ⟨"US:5355",[SingleDecisionsLaw.singleArticle AlcoholLaw.cellarException.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5356 x =>
    ⟨"US:5356",[SingleDecisionsLaw.singleArticle AlcoholLaw.details.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5357 x =>
    ⟨"US:5357",[SingleDecisionsLaw.singleArticle AlcoholLaw.secure.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5361 x =>
    ⟨"US:5361",[SingleDecisionsLaw.singleArticle AlcoholLaw.returnOfWine.rule .outUS_5361
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5363 x =>
    ⟨"US:5363",[SingleDecisionsLaw.singleArticle AlcoholLaw.paidOperations.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5364 x =>
    ⟨"US:5364",[SingleDecisionsLaw.singleArticle AlcoholLaw.naturalImports.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5365 x =>
    ⟨"US:5365",[SingleDecisionsLaw.singleArticle AlcoholLaw.separateOperations.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5366 x =>
    ⟨"US:5366",[SingleDecisionsLaw.singleArticle AlcoholLaw.inspectWine.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5367 x =>
    ⟨"US:5367",[SingleDecisionsLaw.singleArticle AlcoholLaw.wineRecords.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5369 x =>
    ⟨"US:5369",[SingleDecisionsLaw.singleArticle AlcoholLaw.inventory.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5371 x1 x2 x3 =>
    ⟨"US:5371",[SingleDecisionsLaw.singleArticle AlcoholLaw.recompense.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readUS_5372 x =>
    ⟨"US:5372",[SingleDecisionsLaw.singleArticle AlcoholLaw.sampling.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5381 x =>
    ⟨"US:5381",[SingleDecisionsLaw.singleArticle AlcoholLaw.naturalProduction.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5391 x =>
    ⟨"US:5391",[SingleDecisionsLaw.singleArticle AlcoholLaw.noSecondSpirits.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactAlcoholLawRule := readPlan enactAlcoholLawPlan
theorem enactAlcoholLaw_cases (k : String) (x : EnactAlcoholLawInput) (v : Judgments EnactAlcoholLawValue) :
    resolve (enactAlcoholLawRule k) x = some v ↔ permits (enactAlcoholLawRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
