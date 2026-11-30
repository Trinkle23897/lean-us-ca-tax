import TaxLaw.MarketEntries
import TaxLaw.ManufacturerSaleRelief

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- Quantities in pounds. Inputs use an established §4216 unit price. -/
structure MineSales where
  domesticProducerSaleOrUse : Bool
  lignite : Bool
  entireOverburdenOrAuger : Bool
  usExportExempt : Bool
  pounds : Nat
  centsPerShortTon : Nat
  deriving Repr, ToJson, FromJson

def coalThousandths (x : MineSales) : Nat :=
  let s : SourceReading.Subject (Bool × Bool × Bool × Nat) :=
    ⟨some true,(x.domesticProducerSaleOrUse && !x.usExportExempt,x.lignite,
      !x.entireOverburdenOrAuger,x.centsPerShortTon)⟩
  let v : SourceReading.Decision Nat := SpecialExcise.coal.rule.run s
  match v with | .effect n => n | _ => 0

def coalDutyRows (x : MineSales) : TradeRows :=
  let n := coalThousandths x
  let surface := x.entireOverburdenOrAuger

  [[ratioIf (n>0) (n*x.pounds : Nat) 200000000],
   [ratioIf (n>0) n 100000],
   [ratioIf (n>0) n 100000],
   [ratioIf (!surface) 110 100],
   [ratioIf surface 55 100],
   [ratioIf (n>0) (44*x.centsPerShortTon : Nat) 100000],
   [valueIf x.lignite 0],
   [traceIf x.domesticProducerSaleOrUse "Domestic mine, including 638(1)"],
   [traceIf surface "Surface mine"],
   [traceIf (!surface) "Underground mine"],
   [traceIf x.domesticProducerSaleOrUse "Domestic mine, including 638(1)"],
   [ratioIf true x.pounds 2000]]

inductive DoseCategory where
  | diphtheria | tetanus | pertussis | measles | mumps | rubella | polio | hib | hepatitisA | hepatitisB | chickenpox | rotavirus | pneumococcus | seasonalFlu | meningococcus | hpv
  deriving Repr, DecidableEq, ToJson, FromJson
structure DoseSale where
  humanPreventive : Bool
  domesticOrEntered : Bool
  madeSoldOrUsed : Bool
  priorTaxStands : Bool
  categories : List DoseCategory
  dosesNumerator : Nat
  denominator : Nat
  supplied? : Option SaleEvidence := none
  destroyed : Bool := false
  returnedNotForResale : Bool := false
  affectedDate : Option California.Date := none
  filed : Option California.Date := none
  repaidOrAgreed : Bool := false
  writtenConsent : Bool := false
  claimantTaxPaidCentsOnAffected : Nat := 0
  deriving Repr, ToJson, FromJson
def categoryDoses (x : DoseSale) : SpecialExcise.Doses :=
  ⟨x.domesticOrEntered && x.humanPreventive,x.categories.eraseDups.length,x.dosesNumerator⟩
def productRelief (n : Nat) (s : Option SaleEvidence) : Bool :=
  s.any fun x => x.supply.levy == n &&
    (assuredStatus x).any (fun v => v.freeOnUse || v.manufacturerProtected)
def doseTaxNumerator (x : DoseSale) : Nat :=
  let s : SourceReading.Subject SpecialExcise.Doses :=
    ⟨some (x.madeSoldOrUsed && !x.priorTaxStands && !productRelief 4131 x.supplied?),categoryDoses x⟩
  let v : SourceReading.Decision Nat := SpecialExcise.perDose.rule.run s
  match v with | .effect n => n | _ => 0
def doseClaimTimely (x : DoseSale) :=
  let inTime := x.affectedDate.any fun d => d.valid && x.filed.any fun f =>
    f.valid && d.stamp ≤ f.stamp && f.stamp ≤ (Procedure.months d 6).stamp
  inTime && (x.destroyed || x.returnedNotForResale)
def doseRefundable (x : DoseSale) :=
  doseClaimTimely x && (x.repaidOrAgreed || x.writtenConsent)

def doseDutyRows (x : DoseSale) : TradeRows :=
  let dose := categoryDoses x
  let charge := doseTaxNumerator x

  [[ratioIf true charge (100*x.denominator)],
   [ratioIf (charge>0) 75 100],
   [ratioIf (dose.listedHumanPreventiveCategories>1) (75*dose.listedHumanPreventiveCategories : Nat) 100],
   [traceIf (charge>0) "Post-1993 period"],
   [traceIf false "Initial period ended in 1992"],
   [traceIf (charge>0) "Post-1993 period"]]

def doseDefinedRows (x : DoseSale) : TradeRows :=
  let charged := doseTaxNumerator x
  let cat (k : DoseCategory) := ratioIf (charged>0 && x.categories.contains k) 75 100
  let refund := ratioIf (doseRefundable x) x.claimantTaxPaidCentsOnAffected 100

  [[countIf (SpecialExcise.taxableDoses (categoryDoses x)) (categoryDoses x).listedHumanPreventiveCategories],
   [countIf (SpecialExcise.taxableDoses (categoryDoses x)) (categoryDoses x).listedHumanPreventiveCategories],
   [cat .diphtheria],
   [cat .tetanus],
   [cat .pertussis],
   [cat .measles],
   [cat .mumps],
   [cat .rubella],
   [cat .polio],
   [cat .hib],
   [cat .hepatitisA],
   [cat .hepatitisB],
   [cat .chickenpox],
   [cat .rotavirus],
   [cat .pneumococcus],
   [cat .seasonalFlu],
   [cat .meningococcus],
   [cat .hpv],
   [traceIf x.humanPreventive "Human prevention"],
   [traceIf x.domesticOrEntered "US production or entry, including warehouse"],
   [traceIf x.domesticOrEntered "US production or entry, including warehouse"],
   [traceIf (doseClaimTimely x) "Timely claim to abate, credit or refund the imposed tax"],
   [traceIf x.returnedNotForResale "Return to taxpayer"],
   [traceIf x.destroyed "Destruction"],
   [traceIf (doseClaimTimely x) "Alternative abatement of tax imposed", refund],
   [dateIf x.affectedDate.isSome (Procedure.months (x.affectedDate.getD ⟨2025,1,1⟩) 6)],
   [refund],
   [traceIf x.repaidOrAgreed "Repayment agreement"],
   [traceIf x.writtenConsent "Written consent"],
   [valueIf x.priorTaxStands 0],
   [ratioIf x.madeSoldOrUsed charged (100*x.denominator)],
   [traceIf (x.supplied?.any (·.usPossession)) "Possession shipment outside export rule"],
   [ratioIf true charged (100*x.denominator)],
   [traceIf (charged>0) "7652(a)(3) and (b)(3) inapplicable"]]

inductive Angling where
  | pole | component | reel | flyLine | line | spear | leader | lure | bait | fly | hook | bobber | sinker | snap | drayle | swivel | stringer | creel | box | container | portable | vest | net | gaff | disgorger | dressing | terminalOther | tilt | support | electricMotor | naturalBait | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ArcheryClass where
  | qualifyingBow | attachment | relatedEquipment | coveredLongShaft | coveredShortShaft
  | statutoryWoodException | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure SportSale where
  maker : Bool
  typeOfGoods : Angling
  otherLinePounds : Nat := 0
  terminalDesignedAndUsedOnExcludedLine : Bool := false
  alternateClass : ArcheryClass := .other
  firstShaftSale : Bool := true
  items : Nat
  eachIncludingAccessories : Nat
  resaleToRelated465 : Bool := false
  firstSaleTaxableWithoutConstructivePricing : Bool := false
  equivalentIntermediary : Bool := false
  firstTaxProvedCents : Nat := 0
  supplied? : Option SaleEvidence := none
  deriving Repr, ToJson, FromJson

def terminalTackle : List Angling := [.terminalOther,.leader,.lure,.bait,.fly,.hook,.bobber,.sinker,.snap,.drayle,.swivel]
def gearClasses : List Angling := [.stringer,.creel,.box,.container,.portable,.vest,.net,.gaff,.disgorger,.dressing]
def fishingItem (x : SportSale) : SpecialExcise.Fishing :=
  if terminalTackle.contains x.typeOfGoods && x.terminalDesignedAndUsedOnExcludedLine then .excluded
  else match x.typeOfGoods with
  | .pole => .pole
  | .box => .box
  | .electricMotor => .electricMotor
  | .flyLine => .flyLine
  | .line => .line x.otherLinePounds
  | .naturalBait => .naturalBait
  | .other => .excluded
  | _ => .otherListed
def relatedSeller (x : SportSale) := SpecialExcise.taxableFishing (fishingItem x) &&
  ((x.resaleToRelated465 && x.firstSaleTaxableWithoutConstructivePricing) || x.equivalentIntermediary)
def sportsGross (x : SportSale) : Nat :=
  if productRelief 4161 x.supplied? || !(x.maker || relatedSeller x) then 0 else
  let item := fishingItem x
  let unit := if SpecialExcise.taxableFishing item then SpecialExcise.priceFishing item x.eachIncludingAccessories
    else match x.alternateClass with
    | .qualifyingBow | .attachment | .relatedEquipment => 11*x.eachIncludingAccessories
    | .coveredLongShaft | .coveredShortShaft => if x.firstShaftSale then 63 else 0
    | _ => 0
  x.items * unit
def priorSportCredit (x : SportSale) : Nat :=
  if relatedSeller x then min (sportsGross x) x.firstTaxProvedCents else 0

def sportDutyRows (x : SportSale) : TradeRows :=
  let f := SpecialExcise.taxableFishing (fishingItem x)
  let charge (b : Bool) := ratioIf b (sportsGross x) 100
  let arrow (k : ArcheryClass) := charge (!f && x.alternateClass == k)
  let shafts := !f && x.firstShaftSale &&
    (x.alternateClass == .coveredLongShaft || x.alternateClass == .coveredShortShaft)

  List.flatten
    [[[charge f],
      [charge (x.typeOfGoods == .pole)],
      [charge (x.typeOfGoods == .electricMotor)],
      [charge (x.typeOfGoods == .box)],
      [valueIf f x.eachIncludingAccessories],
      [arrow .qualifyingBow],
      [charge (!f && (x.alternateClass == .attachment || x.alternateClass == .relatedEquipment))],
      [arrow .attachment],
      [arrow .relatedEquipment],
      [charge (!f && (x.alternateClass == .attachment || x.alternateClass == .relatedEquipment))],
      [charge shafts],
      [arrow .coveredLongShaft],
      [arrow .coveredShortShaft],
      [ratioIf shafts 39 100]],
     List.replicate 3 [arrow .statutoryWoodException],
     List.replicate 4 [ratioIf shafts 63 100],
     [[traceIf f "Fishing rate has priority"]]]

def anglingGoodsRows (x : SportSale) : TradeRows :=
  let taxable := SpecialExcise.taxableFishing (fishingItem x)
  let f (k : Angling) := traceIf (taxable && x.typeOfGoods == k) "Taxable fishing article"
  let rel := relatedSeller x

  [[traceIf taxable "Sport fishing equipment"],
   [f .pole, f .component],
   [f .reel],
   [f .flyLine, f .line],
   [f .spear],
   [traceIf (taxable && terminalTackle.contains x.typeOfGoods) "Terminal tackle"],
   [f .leader],
   [f .lure],
   [f .bait],
   [f .fly],
   [f .hook],
   [f .bobber],
   [f .sinker],
   [f .snap],
   [f .drayle],
   [f .swivel],
   [valueIf (!taxable) 0],
   [traceIf (gearClasses.contains x.typeOfGoods) "Fishing supplies and accessories"],
   [f .stringer],
   [f .creel],
   [f .box],
   [f .container],
   [f .portable],
   [f .vest],
   [f .net],
   [f .gaff],
   [f .disgorger],
   [f .dressing],
   [f .tilt],
   [f .support],
   [f .electricMotor],
   [ratioIf rel (sportsGross x) 100],
   [traceIf x.firstSaleTaxableWithoutConstructivePricing "Prior taxable sale at actual price"],
   [traceIf x.firstSaleTaxableWithoutConstructivePricing "Prior taxable sale at actual price"],
   [traceIf x.resaleToRelated465 "Related buyer"],
   [ratioIf rel (sportsGross x) 100],
   [ratioIf rel (priorSportCredit x) 100],
   [ratioIf rel (priorSportCredit x) 100],
   [ratioIf rel x.firstTaxProvedCents 100],
   [ratioIf rel (priorSportCredit x) 100],
   [traceIf x.resaleToRelated465 "Related buyer"],
   [traceIf x.equivalentIntermediary "Equivalent intermediary treatment"]]

/-- Tax classification of the invoice is an established input. -/
structure ClassTaxSale where
  sale : California.Date
  taxable4181 : Bool
  tenPercentClass : Bool
  eligible4182aOrC : Bool
  transfer5811Paid : Bool
  class5811a2 : Bool
  appropriatedMilitaryFunds : Bool
  annualRelatedGroupUnits : Nat
  price : Nat
  recordRelief4182d : Bool
  deriving Repr, ToJson, FromJson
def paidOrDeemed (x : ClassTaxSale) :=
  x.eligible4182aOrC && (x.transfer5811Paid || (x.sale.year ≥ 2026 && x.class5811a2))
def unitException (x : ClassTaxSale) := x.eligible4182aOrC && x.annualRelatedGroupUnits < 50
def classLevy (x : ClassTaxSale) :=
  if !x.taxable4181 || paidOrDeemed x || x.appropriatedMilitaryFunds || unitException x then 0
  else (if x.tenPercentClass then 10 else 11)*x.price
def armsExclusionRows (x : ClassTaxSale) : TradeRows :=

  [[valueIf (paidOrDeemed x) 0],
   [valueIf x.appropriatedMilitaryFunds 0],
   [valueIf (unitException x) 0],
   [countIf x.eligible4182aOrC x.annualRelatedGroupUnits, ratioIf x.taxable4181 (classLevy x) 100],
   [traceIf x.recordRelief4182d "Statutory recordkeeping relief"]]

inductive ManufacturerLot where
  | coal (x : MineSales)
  | doses (x : DoseSale)
  | sport (x : SportSale)
  | assessed (x : ClassTaxSale)
  deriving Repr, ToJson, FromJson
structure LotCharge where
  centsNumerator : Nat
  denominator : Nat
  creditOrRefundCents : Nat
  deriving Repr, DecidableEq, ToJson
def taxedLot : ManufacturerLot → Option LotCharge
  | .coal x => some ⟨coalThousandths x*x.pounds,2000000,0⟩
  | .doses x =>
    if x.denominator > 0 && x.supplied?.all (fun s => s.supply.levy == 4131 && (assuredStatus s).isSome) then
      some ⟨doseTaxNumerator x,x.denominator,if doseRefundable x then x.claimantTaxPaidCentsOnAffected else 0⟩
    else none
  | .sport x =>
    if x.supplied?.all (fun s => s.supply.levy == 4161 && (assuredStatus s).isSome) then
      some ⟨sportsGross x,1,priorSportCredit x⟩ else none
  | .assessed x => if x.sale.valid then some ⟨classLevy x,1,0⟩ else none

def mineLotTax : MineSales := ⟨true,false,false,false,1000,2000⟩
def tripleDose : DoseSale :=
  {humanPreventive := true, domesticOrEntered := true, madeSoldOrUsed := true, priorTaxStands := false,
   categories := [.measles,.rubella,.mumps,.rubella], dosesNumerator := 3, denominator := 2}
def sportLot : SportSale := {maker := true,typeOfGoods := .pole, items := 3,eachIncludingAccessories := 125}
def classFifty : ClassTaxSale :=
  ⟨⟨2025,12,31⟩,true,false,true,false,true,false,50,100,false⟩
theorem fractional_combination_distinct :
    taxedLot (.doses tripleDose) = some ⟨675,2,0⟩ ∧
    taxedLot (.coal mineLotTax) = some ⟨88000000,2000000,0⟩ := by decide +kernel
theorem timely_abatement_and_separate_refund_conditions :
    let x := {tripleDose with
      destroyed := true, affectedDate := some ⟨2025,1,1⟩, filed := some ⟨2025,7,1⟩}
    doseClaimTimely x = true ∧ doseRefundable x = false ∧
      doseRefundable {x with writtenConsent := true} = true := by decide +kernel

theorem unit_caps_and_export_proof :
    sportsGross sportLot = 3000 ∧
    sportsGross {sportLot with supplied? := some exportedSupply} = 0 := by decide +kernel
theorem aggregate_and_effective_quarter :
    classLevy {classFifty with annualRelatedGroupUnits := 49} = 0 ∧ classLevy classFifty = 1100 ∧
    classLevy {classFifty with sale := ⟨2026,1,1⟩} = 0 := by decide +kernel

def articleTaxCalcRule (k : String) (x : ManufacturerLot) : Option (Resolution LotCharge) := do
  let ok : Bool := match x with
    | .coal _ => k == "US:4121"
    | .doses _ => k == "US:4131" || k == "US:4132"
    | .sport _ => k == "US:4161" || k == "US:4162"
    | .assessed _ => k == "US:4182"
  guard ok
  let r ← taxedLot x
  return .onlyWhen true r r

theorem articleTaxCalc_exact (k : String) (x : ManufacturerLot) (r : LotCharge) :
    resolve (articleTaxCalcRule k) x = some r ↔ permits (articleTaxCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ManufacturedQuestion where
  | coalDuty (facts : MineSales)
  | doseDuty (facts : DoseSale)
  | doseDefined (facts : DoseSale)
  | sportDuty (facts : SportSale)
  | anglingGoods (facts : SportSale)
  | armsExclusion (facts : ClassTaxSale)
  deriving Repr, ToJson, FromJson

def articleTaxPlan : ManufacturedQuestion → Plan TradeEffect
  | .coalDuty x => ⟨"US:4121",coalDutyRows x⟩
  | .doseDuty x => ⟨"US:4131",doseDutyRows x⟩
  | .doseDefined x => ⟨"US:4132",doseDefinedRows x⟩
  | .sportDuty x => ⟨"US:4161",sportDutyRows x⟩
  | .anglingGoods x => ⟨"US:4162",anglingGoodsRows x⟩
  | .armsExclusion x => ⟨"US:4182",armsExclusionRows x⟩

abbrev articleTaxRule := readPlan articleTaxPlan
theorem articleTax_cases (k : String) (x : ManufacturedQuestion) (v : Judgments TradeEffect) :
    resolve (articleTaxRule k) x = some v ↔ permits (articleTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
