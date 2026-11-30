import TaxLaw.MarketEntries
import TaxLaw.BeverageLiability

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for DrinkTaxes.WineStatus
/-- A homogeneous lot in one removal/claim period. Prior units are measured
    after the required allocations to related parties, producers and importers. -/
structure DrinkTaxReturn where
  shipment : DrinkTaxes.Shipment
  wine? : Option DrinkTaxes.WineStatus := none
  qualifiedProducer : Bool := false
  foreign : Bool := false
  assignedUnitsAvailable : Nat := 0
  authorizedBondedTransfereeProducerTitle : Bool := false
  periodInterestPpm : Nat := 0
  eligibleWineAlcoholBps : Nat := 0
  wineShareBps : Nat := 0
  eligibleFlavorShareBps : Nat := 0
  illegalUntaxedDisposition : Bool := false
  unauthorizedProductionOrSmuggling : Bool := false
  householdExempt : Bool := false
  bottlingOnly : Bool := false
  fraud : Bool := false
  fermentedBasis5052 : Bool := true
  saleAtBrewery : Bool := false
  bonded : Bool := false
  distillerStatus : Bool := false
  processorStatus : Bool := false
  warehouseman : Bool := false
  containerMilligallons : Nat := 0
  approvedContainer : Bool := false
  denaturedArticle : Bool := false
  prShipment : Bool := false
  possessionExport : Bool := false
  later5232BeverageWithdrawal : Bool := false
  fullBeverageDutyCents : Nat := 0
  priorCustomsDutyCents : Nat := 0
  deriving Repr, ToJson, FromJson

def beerDefined (x : DrinkTaxReturn) := x.fermentedBasis5052 && x.shipment.alcoholBps ≥ 50
def chargedDrink (x : DrinkTaxReturn) : DrinkTaxes.Shipment :=
  let m := x.shipment
  let k := (x.wine?.map DrinkTaxes.wineClass).getD m.kind
  let active := !(k == .beer && !beerDefined x) && !(k != .distillate && x.householdExempt)
  let domestic := (x.qualifiedProducer || (DrinkTaxes.isWine k && x.authorizedBondedTransfereeProducerTitle)) &&
    !(k == .distillate && x.bottlingOnly)
  let r : DrinkTaxes.Relief :=
    if x.unauthorizedProductionOrSmuggling then .none
    else if x.foreign then (if m.reduction == .electedImportAssigned then m.reduction else .none)
    else if domestic && m.reduction == .domesticEligible then m.reduction else .none
  {m with kind := k, reduction := r, wineGallons := if active then m.wineGallons else 0}
def winePartCredit (x : DrinkTaxReturn) :=
  if x.eligibleWineAlcoholBps == 0 then 0 else
    (13500-DrinkTaxes.baseRate x.eligibleWineAlcoholBps .quietWine)*x.wineShareBps
def flavorCredit (x : DrinkTaxReturn) := 13500*min 250 x.eligibleFlavorShareBps
def customsDifference (x : DrinkTaxReturn) :=
  if x.later5232BeverageWithdrawal then x.fullBeverageDutyCents-x.priorCustomsDutyCents else 0

/-- Account in scaled units until the final rounding to cents. Credits for a
    single product cannot exceed tax at the applicable rate in each band. -/
def craftUnits (x : DrinkTaxReturn) (s : DrinkTaxes.Shipment) :=
  let qty := DrinkTaxes.unitQty s
  if s.reduction == .none then 0
  else if x.foreign then min qty (x.assignedUnitsAvailable*DrinkTaxes.scale s.kind) else qty
def adjustedSpiritTax (x : DrinkTaxReturn) (s : DrinkTaxes.Shipment) (craft : Bool) : Nat :=
  let startQ := 5000*s.statutoryUnitsConsumedBefore
  let eligible := if craft then craftUnits x s else 0
  let low := DrinkTaxes.countIn startQ eligible (100000*5000)
  let both := DrinkTaxes.countIn startQ eligible (22230000*5000)
  let applyRate (rate : Nat) := 10000*rate-(winePartCredit x+flavorCredit x)
  low*applyRate 2700+(both-low)*applyRate 13340+(DrinkTaxes.unitQty s-both)*applyRate 13500
def drinkBeforeCredit (x : DrinkTaxReturn) (s : DrinkTaxes.Shipment) (craft : Bool) :=
  let discount := if !craft then 0 else
    DrinkTaxes.benefit s (s.statutoryUnitsConsumedBefore*DrinkTaxes.scale s.kind) (craftUnits x s)
  10000*(DrinkTaxes.original s-discount)
structure DrinkAccount where
  category : DrinkTaxes.TaxedKind
  creditAtPaymentCents : Nat
  effectiveCraftBenefitCents : Nat
  initialTaxCents : Nat
  netBeforeInterestCents : Nat
  importerRefundCents : Nat
  interestCents : Nat
  deriving Repr, DecidableEq, ToJson
def drinkBill (x : DrinkTaxReturn) : DrinkAccount :=
  let s := chargedDrink x
  let denominator := 100000*DrinkTaxes.scale s.kind
  let cents (amt : Nat) := (amt + denominator/2)/denominator
  let spirits := s.kind == .distillate
  let net (craft : Bool) := cents (if spirits then adjustedSpiritTax x s craft else drinkBeforeCredit x s craft)
  let ordinary := net false
  let reduced := net true
  let benefit := ordinary-reduced
  let initial := if x.foreign then ordinary else reduced
  let component := cents (drinkBeforeCredit x s (!x.foreign))-initial
  let other := if spirits then customsDifference x else 0
  let principal := initial-reduced
  let interest := (principal*x.periodInterestPpm+500000)/1000000
  ⟨s.kind,component,benefit,initial+other,reduced+other,principal+interest,interest⟩
def priceDrinks (x : DrinkTaxReturn) : Option DrinkAccount := do
  guard (x.wineShareBps+x.eligibleFlavorShareBps ≤ 10000 &&
    x.eligibleWineAlcoholBps ≤ 2400 && x.shipment.alcoholBps ≤ 10000 &&
    x.wine?.all (fun w => w.abvHundredthsPct == x.shipment.alcoholBps) &&
    (!DrinkTaxes.isWine x.shipment.kind || x.wine?.isSome))
  return drinkBill x

def borderSpirits : DrinkTaxReturn :=
  {shipment := ⟨.distillate,2,5000,0,.electedImportAssigned,99999⟩,
   foreign := true, assignedUnitsAvailable := 2, eligibleWineAlcoholBps := 1200, wineShareBps := 3000}
def orchardTax : DrinkTaxReturn :=
  {shipment := ⟨.quietWine,1000,849,0,.domesticEligible,0⟩,qualifiedProducer := true,
   wine? := some ⟨849,640,true,false,false⟩}
def brewDuty : DrinkTaxReturn :=
  {shipment := ⟨.beer,62,500,2000000,.domesticEligible,59999⟩,qualifiedProducer := true}
theorem craft_brackets_and_content_ceiling :
    (drinkBill borderSpirits).initialTaxCents = 1954 ∧
    (drinkBill borderSpirits).netBeforeInterestCents = 961 ∧
    (drinkBill brewDuty).netBeforeInterestCents = 1950 ∧
    (drinkBill orchardTax).netBeforeInterestCents = 16400 := by decide +kernel

def spiritTaxRows (x : DrinkTaxReturn) : TradeRows :=
  let s := chargedDrink x
  let a := drinkBill x
  let spirit := s.kind == .distillate
  let wine := DrinkTaxes.isWine s.kind
  let benefits := s.reduction != .none
  let assigned := s.reduction == .electedImportAssigned
  let due (b : Bool) := ratioIf b a.netBeforeInterestCents 100
  let paid (b : Bool) := ratioIf (b && x.foreign) a.initialTaxCents 100
  let benefit (b : Bool) := ratioIf b a.effectiveCraftBenefitCents 100
  let election (b : Bool) := traceIf (b && assigned) "Import assignment and controlled-group allocation"
  let refund (b : Bool) := ratioIf (b && assigned) a.importerRefundCents 100
  let interest (b : Bool) := ratioIf (b && assigned) a.interestCents 100

  List.flatten
    [[[due spirit],
      [due spirit],
      [due (spirit && x.wine?.isSome)],
      [due (spirit && x.illegalUntaxedDisposition)],
      [due (spirit && x.illegalUntaxedDisposition)],
      [due (x.illegalUntaxedDisposition && s.alcoholBps≥50)],
      [due (spirit && x.foreign)],
      [ratioIf (spirit && x.later5232BeverageWithdrawal) (customsDifference x) 100],
      [due (spirit && x.prShipment)],
      [traceIf spirit "Tax attaches at existence"],
      [benefit spirit],
      [ratioIf (spirit && benefits) 270 100],
      [ratioIf (spirit && benefits) 1334 100]],
     List.replicate 5 [benefit spirit],
     List.replicate 3 [election spirit],
     [[countIf assigned x.assignedUnitsAvailable],
      [countIf (assigned && spirit) 22230000]],
     List.replicate 5 [election spirit],
     List.replicate 5 [refund spirit],
     [[paid spirit],
      [due spirit],
      [interest spirit],
      [refund spirit],
      [countIf (spirit && assigned) 90],
      [valueIf (spirit && x.bottlingOnly && !x.foreign) 0],
      [checkIf x.prShipment "7652 and 5314"]]]

def spiritScopeRows (x : DrinkTaxReturn) : TradeRows :=
  let s := chargedDrink x
  let a := drinkBill x
  let spirit := s.kind == .distillate
  let due (b : Bool) := ratioIf b a.netBeforeInterestCents 100

  List.flatten
    [List.replicate 3 [traceIf x.qualifiedProducer "Qualified distilled spirits plant and operation"],
     [[traceIf x.bonded "Bonded premises"]],
     List.replicate 5 [traceIf x.distillerStatus "Distiller under 5002(a)(4)"],
     List.replicate 4 [traceIf (x.processorStatus || x.bottlingOnly) "Processor"],
     List.replicate 4 [checkIf x.processorStatus "Exclude distilling, authorized immediate consumption and pharmacy operations"],
     [[traceIf x.warehouseman "Warehouseman"],
      [due spirit],
      [traceIf (spirit && x.containerMilligallons>1000) "Bulk"],
      [ratioIf spirit (DrinkTaxes.unitQty s) 5000],
      [ratioIf spirit (DrinkTaxes.unitQty s) 5000],
      [countIf x.approvedContainer x.containerMilligallons],
      [countIf x.approvedContainer x.containerMilligallons],
      [traceIf x.denaturedArticle "Chapter 51 article"],
      [traceIf x.possessionExport "Export includes possessions"],
      [checkIf spirit "5102"],
      [checkIf spirit "5121(c)"],
      [checkIf spirit "5121(c)"],
      [checkIf spirit "5122(c)"],
      [checkIf true "Chapter 79"]]]

def ingredientRateRows (x : DrinkTaxReturn) : TradeRows :=
  let s := chargedDrink x
  let a := drinkBill x
  let spirit := s.kind == .distillate

  List.flatten
    [List.replicate 3 [ratioIf spirit (winePartCredit x) 10000000],
     [[ratioIf spirit (flavorCredit x) 10000000]],
     List.replicate 4 [ratioIf spirit a.creditAtPaymentCents 100],
     [[checkIf (spirit && x.foreign) "Import proof requirements"]],
     List.replicate 5 [ratioIf (spirit && x.eligibleWineAlcoholBps>0) (winePartCredit x) 10000000],
     List.replicate 5 [ratioIf (spirit && x.eligibleFlavorShareBps>0) (min 250 x.eligibleFlavorShareBps) 10000]]

def wineLevyRows (x : DrinkTaxReturn) : TradeRows :=
  let s := chargedDrink x
  let a := drinkBill x
  let wine := DrinkTaxes.isWine s.kind
  let benefits := s.reduction != .none
  let assigned := s.reduction == .electedImportAssigned
  let due (b : Bool) := ratioIf b a.netBeforeInterestCents 100
  let paid (b : Bool) := ratioIf (b && x.foreign) a.initialTaxCents 100
  let benefit (b : Bool) := ratioIf b a.effectiveCraftBenefitCents 100
  let election (b : Bool) := traceIf (b && assigned) "Import assignment and controlled-group allocation"
  let refund (b : Bool) := ratioIf (b && assigned) a.importerRefundCents 100
  let interest (b : Bool) := ratioIf (b && assigned) a.interestCents 100

  List.flatten
    [[[due (wine || x.wine?.isSome)],
      [due (s.kind == .quietWine && s.alcoholBps≤1600)],
      [due (s.kind == .quietWine && s.alcoholBps>1600 && s.alcoholBps≤2100)],
      [due (s.kind == .quietWine && s.alcoholBps>2100)],
      [due (s.kind == .sparkling)],
      [due (s.kind == .carbonated)],
      [due (s.kind == .cider)],
      [benefit wine]],
     List.replicate 3 [benefit (wine && s.kind != .cider)],
     [[benefit wine]],
     List.replicate 4 [benefit (s.kind == .cider)],
     List.replicate 4 [benefit wine],
     [[due wine]],
     List.replicate 5 [traceIf (wine && benefits && x.authorizedBondedTransfereeProducerTitle) "Transferee takes producer credit"],
     List.replicate 4 [election wine],
     [[countIf (wine && assigned) 750000]],
     List.replicate 4 [election wine],
     List.replicate 5 [refund wine],
     [[paid wine],
      [due wine],
      [interest wine],
      [refund wine],
      [countIf (wine && assigned) 90],
      [checkIf wine "Producer and transferee records"],
      [countIf wine s.wineGallons],
      [checkIf wine "Treasury method of measuring quantity"],
      [due (wine && x.unauthorizedProductionOrSmuggling)]],
     List.replicate 9 [due (s.kind == .cider)],
     List.replicate 13 [traceIf (x.wine?.any (fun w => w.honeyMeadOrLowGrapeSpecialRule) && s.kind == .quietWine) "Mead or low alcohol grape wine treated as still"]]

def beerLevyRows (x : DrinkTaxReturn) : TradeRows :=
  let s := chargedDrink x
  let a := drinkBill x
  let beer := s.kind == .beer
  let assigned := s.reduction == .electedImportAssigned
  let due (b : Bool) := ratioIf b a.netBeforeInterestCents 100
  let paid (b : Bool) := ratioIf (b && x.foreign) a.initialTaxCents 100
  let benefit (b : Bool) := ratioIf b a.effectiveCraftBenefitCents 100
  let election (b : Bool) := traceIf (b && assigned) "Import assignment and controlled-group allocation"
  let refund (b : Bool) := ratioIf (b && assigned) a.importerRefundCents 100
  let interest (b : Bool) := ratioIf (b && assigned) a.interestCents 100

  List.flatten
    [[[due beer],
      [benefit (beer && !x.foreign)],
      [benefit (beer && !x.foreign)],
      [election beer],
      [due beer],
      [ratioIf beer (DrinkTaxes.unitQty s) 31],
      [benefit (beer && DrinkTaxes.small s)],
      [checkIf beer "Regulatory controls and measurement"],
      [checkIf beer "Regulatory controls and measurement"]],
     List.replicate 4 [election beer],
     [[countIf (assigned && beer) 6000000]],
     List.replicate 4 [election beer],
     List.replicate 3 [countIf beer s.statutoryUnitsConsumedBefore],
     List.replicate 5 [refund beer],
     [[paid beer],
      [due beer],
      [interest beer],
      [refund beer],
      [countIf (beer && assigned) 90],
      [traceIf (beer && !x.fraud) "Materials do not establish taxable quantity"],
      [due (beer && x.unauthorizedProductionOrSmuggling)],
      [traceIf (beer && x.qualifiedProducer) "Qualified brewery"],
      [valueIf (beer && x.householdExempt) 0]]]

def beerScopeRows (x : DrinkTaxReturn) : TradeRows :=
  let s := chargedDrink x
  let a := drinkBill x
  let beer := s.kind == .beer
  let due (b : Bool) := ratioIf b a.netBeforeInterestCents 100

  [[traceIf (beer && beerDefined x) "Taxable beer"],
   [countIf beer s.wineGallons],
   [due (beer && !x.saleAtBrewery)],
   [due (beer && x.saleAtBrewery)],
   [due (beer && !x.saleAtBrewery)],
   [traceIf (beer && x.qualifiedProducer && !x.householdExempt) "Brewer"]]

def rateDenialRows (x : DrinkTaxReturn) : TradeRows :=
  let s := chargedDrink x
  let a := drinkBill x
  let spirit := s.kind == .distillate
  let beer := s.kind == .beer
  let wine := DrinkTaxes.isWine s.kind
  let due (b : Bool) := ratioIf b a.netBeforeInterestCents 100
  let benefit (b : Bool) := ratioIf b a.effectiveCraftBenefitCents 100

  [[due x.unauthorizedProductionOrSmuggling],
   [benefit (beer && x.unauthorizedProductionOrSmuggling)],
   [benefit (wine && x.unauthorizedProductionOrSmuggling)],
   [benefit (spirit && x.unauthorizedProductionOrSmuggling)]]

def beverageRatesCalcRule (k : String) (x : DrinkTaxReturn) : Option (Resolution DrinkAccount) := do
  guard (["US:5001","US:5002","US:5010","US:5041","US:5051","US:5052","US:5067"].contains k)
  let r ← priceDrinks x
  return .onlyWhen true r r

theorem beverageRatesCalc_exact (k : String) (x : DrinkTaxReturn) (r : DrinkAccount) :
    resolve (beverageRatesCalcRule k) x = some r ↔ permits (beverageRatesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive BeverageRatesQuestion where
  | spiritTax (facts : DrinkTaxReturn)
  | spiritScope (facts : DrinkTaxReturn)
  | ingredientRate (facts : DrinkTaxReturn)
  | wineLevy (facts : DrinkTaxReturn)
  | beerLevy (facts : DrinkTaxReturn)
  | beerScope (facts : DrinkTaxReturn)
  | rateDenial (facts : DrinkTaxReturn)
  deriving Repr, ToJson, FromJson

def beverageRatesPlan : BeverageRatesQuestion → Plan TradeEffect
  | .spiritTax x => ⟨"US:5001",spiritTaxRows x⟩
  | .spiritScope x => ⟨"US:5002",spiritScopeRows x⟩
  | .ingredientRate x => ⟨"US:5010",ingredientRateRows x⟩
  | .wineLevy x => ⟨"US:5041",wineLevyRows x⟩
  | .beerLevy x => ⟨"US:5051",beerLevyRows x⟩
  | .beerScope x => ⟨"US:5052",beerScopeRows x⟩
  | .rateDenial x => ⟨"US:5067",rateDenialRows x⟩

abbrev beverageRatesRule := readPlan beverageRatesPlan
theorem beverageRates_cases (k : String) (x : BeverageRatesQuestion) (v : Judgments TradeEffect) :
    resolve (beverageRatesRule k) x = some v ↔ permits (beverageRatesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
