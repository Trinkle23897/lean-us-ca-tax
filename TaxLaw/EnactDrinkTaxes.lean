import TaxLaw.StatuteFormats
import TaxLaw.BeverageLiability
import TaxLaw.BeverageSales
import TaxLaw.BeverageSurtax
import TaxLaw.DrawbackClaims
import TaxLaw.IndividualRules

namespace TaxLaw.SectionDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open SectionRule (governed asserted)

inductive EnactDrinkTaxesInput where
  | readCA_32001 («input» : Unit)
  | readCA_32003 («input» : Bool × Bool × Bool × Bool)
  | readCA_32005 («liableUnderThisPart» : Bool)
  | readCA_32007 («input» : Bool × Bool)
  | readCA_32052 («input» : Bool × Bool × Nat × Bool)
  | readCA_32053 («input» : Bool × Bool × Nat × Bool)
  | readCA_32054 («qualifyingLicenseeAndCarrierSale» : Bool) («entireUseOutside» : Bool)
  | readCA_32172 («input» : Bool)
  | readCA_32173 («input» : TaxLaw.DrinkTaxes.Report)
  | readCA_32174 («input» : Bool)
  | readCA_32175 («input» : TaxLaw.DrinkTaxes.Report)
  | readCA_32178 («input» : Bool × Nat)
  | readCA_32179 («input» : Bool)
  | readCA_32202 («inStateCarrierSalesMonth» : TaxLaw.Date) («s» : TaxLaw.DrinkTaxes.Sale)
  | readCA_32213 («input» : Bool)
  | readCA_32214 («input» : Bool × Nat)
  | readCA_32221 («unpaidLicensedStockAt1991Cutoff» : Bool) («exceptedStock» : Bool) («s» : TaxLaw.DrinkTaxes.Sale)
  | readCA_32222 («input» : TaxLaw.DrinkTaxes.Sale)
  | readCA_32223 («chapterNo» : Nat) («contrary» : Bool)
  | readUS_5055 («input» : Bool × Nat)
  | readUS_5065 («withinExteriorBoundariesOfUS» : Bool)
  | readUS_5102 («coveredStill» : Bool) («coveredCondenser» : Bool)
  | readUS_5112 («input» : Bool)
  | readUS_5113 («input» : Bool)
  | readUS_5068 («input» : Unit)
  deriving Repr, ToJson, FromJson

inductive EnactDrinkTaxesValue where
  | instruction (value : SourceReading.Decision (String))
  | test (value : SourceReading.Decision (Bool))
  | outCA_32178 (value : SourceReading.Decision (String × Nat))
  | outCA_32202 (value : SourceReading.Decision (Nat × TaxLaw.Date × String))
  | outCA_32221 (value : SourceReading.Decision (Nat × California.Date))
  | amountOrCount (value : SourceReading.Decision (Nat))
  deriving Repr, ToJson, DecidableEq

def enactDrinkTaxesPlan : EnactDrinkTaxesInput → Plan EnactDrinkTaxesValue
  | .readCA_32001 x =>
    ⟨"32001",[SingleDecisionsLaw.singleArticle DrinkTaxes.name.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32003 x =>
    ⟨"32003",[SingleDecisionsLaw.singleArticle DrinkTaxes.scopeSale.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32005 x =>
    ⟨"32005",[SingleDecisionsLaw.singleArticle DrinkTaxes.taxpayer.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32007 x =>
    ⟨"32007",[SingleDecisionsLaw.singleArticle DrinkTaxes.proceeding.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32052 x =>
    ⟨"32052",[SingleDecisionsLaw.singleArticle DrinkTaxes.tradeUse.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32053 x =>
    ⟨"32053",[SingleDecisionsLaw.singleArticle DrinkTaxes.taxFreeSale.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32054 x1 x2 =>
    ⟨"32054",[SingleDecisionsLaw.singleArticle DrinkTaxes.outsideUse.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_32172 x =>
    ⟨"32172",[SingleDecisionsLaw.singleArticle DrinkTaxes.workers.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32173 x =>
    ⟨"32173",[SingleDecisionsLaw.singleArticle DrinkTaxes.wineryRemoval.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32174 x =>
    ⟨"32174",[SingleDecisionsLaw.singleArticle DrinkTaxes.grower.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32175 x =>
    ⟨"32175",[SingleDecisionsLaw.singleArticle DrinkTaxes.incoming.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32178 x =>
    ⟨"32178",[SingleDecisionsLaw.singleArticle DrinkTaxes.wineExport.rule .outCA_32178
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32179 x =>
    ⟨"32179",[SingleDecisionsLaw.singleArticle DrinkTaxes.claimsProcedure.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32202 x1 x2 =>
    ⟨"32202",[SingleDecisionsLaw.singleArticle DrinkTaxes.carrierSales.rule .outCA_32202
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readCA_32213 x =>
    ⟨"32213",[SingleDecisionsLaw.singleArticle DrinkTaxes.partialService.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32214 x =>
    ⟨"32214",[SingleDecisionsLaw.singleArticle DrinkTaxes.foodIndustry.rule .outCA_32178
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32221 x1 x2 x3 =>
    ⟨"32221",[SingleDecisionsLaw.singleArticle DrinkTaxes.historicFloor.rule .outCA_32221
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2,x3))]⟩
  | .readCA_32222 x =>
    ⟨"32222",[SingleDecisionsLaw.singleArticle DrinkTaxes.stateExcise.rule .amountOrCount
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readCA_32223 x1 x2 =>
    ⟨"32223",[SingleDecisionsLaw.singleArticle DrinkTaxes.surtaxRules.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_5055 x =>
    ⟨"US:5055",[SingleDecisionsLaw.singleArticle DrinkTaxes.beerExport.rule .outCA_32178
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5065 x =>
    ⟨"US:5065",[SingleDecisionsLaw.singleArticle DrinkTaxes.exterior.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5102 x1 x2 =>
    ⟨"US:5102",[SingleDecisionsLaw.singleArticle DrinkTaxes.deemedMaker.rule .test
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) (x1,x2))]⟩
  | .readUS_5112 x =>
    ⟨"US:5112",[SingleDecisionsLaw.singleArticle DrinkTaxes.claimant.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5113 x =>
    ⟨"US:5113",[SingleDecisionsLaw.singleArticle DrinkTaxes.verifyClaim.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩
  | .readUS_5068 x =>
    ⟨"US:5068",[SingleDecisionsLaw.singleArticle DrinkTaxes.generalProcedures.rule .instruction
      (fun _ => governed _ _) (fun _ => asserted _) (SourceReading.Subject.mk (some true) x)]⟩

def enactDrinkTaxesRule := readPlan enactDrinkTaxesPlan
theorem enactDrinkTaxes_cases (k : String) (x : EnactDrinkTaxesInput) (v : Judgments EnactDrinkTaxesValue) :
    resolve (enactDrinkTaxesRule k) x = some v ↔ permits (enactDrinkTaxesRule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SectionDecisionsLaw
