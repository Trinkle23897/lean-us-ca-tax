import TaxLaw.MarketEntries
import TaxLaw.IslandResidence
import TaxLaw.FiniteTaxReference

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure IslandJurisdiction where
  area : International.Possession
  overrideOrganicOrSubchapter : Bool
  taxImposedThere : Bool
  deriving Repr, ToJson, FromJson

structure RumEntry where
  origin : Option International.Possession
  arrival : California.Date
  enteredUS : Bool
  localConsumption : Bool
  producedHere : Bool
  withdrawn : Bool
  exception5314 : Bool
  spirit : Bool
  qualifiesRum : Bool
  specialSubsidy : Bool
  differentKind : Bool
  largerAmount : Bool
  nonbeverageProduct : Bool
  domesticEquivalentCents : Nat
  collectedIgnoring5001cCents : Nat
  refundableIgnoring5001c4Cents : Nat
  hundredthsProofGallons : Nat
  rumBps : Nat
  localMaterials : Nat
  directProcessing : Nat
  valueAtEntry : Nat
  advanceVI : Nat
  grantAvailableVI : Nat
  deriving Repr, ToJson, FromJson

structure IslandExport where
  area : International.Possession
  usManufacture : Bool
  paidDrawbackAllowed : Bool
  localEquivalentCents : Nat
  federalPaidCents : Nat
  deriving Repr, ToJson, FromJson

structure IslandBalance where
  area : International.Possession
  resident931Or932c : Bool
  collections : Nat
  credits : Nat
  refunds : Nat
  stationedExemptWithheld : Nat
  federalEmployeeOtherWithheld : Nat
  deriving Repr, ToJson, FromJson

structure RumSettlement where
  assessedLikeDomesticCents : Option Nat
  qualifiesProduction : Bool
  coverRateCents : Nat
  nonbeverageDrawbackRateBase : Option Nat
  transferCents : Nat
  remainingTreasuryCents : Nat
  viGrantExcessCents : Nat
  deriving Repr, DecidableEq, ToJson

-- PL 119-21 §70427 applies to spirits brought in after December 31, 2025.
def rumCoverLimit (arrival : California.Date) : Nat :=
  if (19990630 < arrival.stamp && arrival.stamp < 20220101) || arrival.stamp > 20251231
    then 1325 else 1050

def rumReceipts (x : RumEntry) : RumSettlement :=
  let pr := x.origin == some .puertoRico
  let vi := x.origin == some .virginIslands
  let imported := x.enteredUS && (vi || (pr && x.producedHere && x.withdrawn)) && !x.exception5314
  let produced := x.producedHere && (vi || pr) &&
    (if x.spirit then x.rumBps ≥ 9200 && x.rumBps ≤ 10000 else
      vi || 2*(x.localMaterials+x.directProcessing) ≥ x.valueAtEntry)
  let subsidy := !x.spirit && x.specialSubsidy && (x.differentKind || x.largerAmount)
  let food := (pr || vi) && x.enteredUS && x.spirit && x.nonbeverageProduct
  let third := !imported && x.enteredUS && x.spirit && x.qualifiesRum
  let covered := !food && ((produced && !subsidy && (x.enteredUS || (pr && x.localConsumption))) || third)
  let rate := min (rumCoverLimit x.arrival) 1350
  let gross := x.collectedIgnoring5001cCents
  let adjusted := if vi && !third then gross*99/100 else gross
  let net := adjusted-x.refundableIgnoring5001c4Cents
  let total := if !covered then 0 else
    if x.spirit then min net (rate*x.hundredthsProofGallons/100) else net
  ⟨if imported then some x.domesticEquivalentCents else none,produced,rate,
    if food then some rate else none,total,if vi && !third then total-x.advanceVI else 0,
    if vi then x.grantAvailableVI-500000000 else 0⟩

def rumEntrySample : RumEntry :=
  ⟨some .puertoRico,⟨2025,12,31⟩,true,false,true,true,false,true,true,false,false,false,false,
    135000,135000,0,10000,9200,0,0,0,0,0⟩

theorem island_coverover_switch :
    (rumReceipts rumEntrySample).transferCents = 105000 ∧
    (rumReceipts {rumEntrySample with arrival := ⟨2026,1,1⟩}).transferCents = 132500 ∧
    (rumReceipts {rumEntrySample with rumBps := 9199}).transferCents = 0 := by decide +kernel

def treasuryIncome (x : IslandBalance) : Int :=
  if x.area == .puertoRico then 0 else
    (if x.resident931Or932c then (x.collections : Int)-x.credits-x.refunds
      else (x.federalEmployeeOtherWithheld : Int)) + x.stationedExemptWithheld

inductive IslandSettlement where
  | scope (extended : Bool) (usCollections : Bool)
  | shipment (receipt : RumSettlement)
  | outbound (destinationCents : Option Nat) (exempt : Bool) (drawbackCents : Nat)
  | annual (net : Int)
  | ref (citation : String)
  deriving Repr, DecidableEq, ToJson

def islandAssessmentValue (x : IslandJurisdiction) : IslandSettlement :=
  .scope (!x.overrideOrganicOrSubchapter) (!x.overrideOrganicOrSubchapter && x.taxImposedThere)

def rumRemittanceValue (x : RumEntry) : IslandSettlement :=
  .shipment (rumReceipts x)

def islandDestinationValue (x : IslandExport) : IslandSettlement :=
  let exempt := x.area != .northernMarianas
  .outbound (if x.area == .virginIslands || (x.area == .puertoRico && x.usManufacture)
    then some x.localEquivalentCents else none) exempt
    (if exempt && x.paidDrawbackAllowed then x.federalPaidCents else 0)

def islandIncomeAccountValue (x : IslandBalance) : IslandSettlement :=
  .annual (treasuryIncome x)

def islandReferenceValue (x : Fin 4) : IslandSettlement :=
  .ref (["Ch. 2","Ch. 21","§931","§933"][x.val]?.getD "")


def islandAssessmentRows (x : IslandJurisdiction) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [[[ok (!x.overrideOrganicOrSubchapter)],
      [ok (!x.overrideOrganicOrSubchapter)]],
     List.replicate 3 [ok (!x.overrideOrganicOrSubchapter && x.taxImposedThere)],
     [[ok (!x.overrideOrganicOrSubchapter)],
      [traceIf (x.area == .virginIslands) "Chapters 2 and 21"],
      [traceIf (x.area == .virginIslands) "Income liability independent of organic-act remittance"]]]

def rumRemittanceRows (x : RumEntry) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let d := rumReceipts x
  let pr := x.origin == some .puertoRico
  let vi := x.origin == some .virginIslands
  let imported := d.assessedLikeDomesticCents.isSome
  let third := !imported && x.enteredUS && x.spirit && x.qualifiesRum

  List.flatten
    [[[pay (pr && imported) x.domesticEquivalentCents],
      [checkIf (pr && imported) "Regulated collection"],
      [pay (pr && d.qualifiesProduction) d.transferCents],
      [pay (vi && imported) x.domesticEquivalentCents],
      [traceIf (vi && imported) "Local excise exemption"],
      [pay (vi && d.qualifiesProduction) d.transferCents],
      [pay vi x.advanceVI],
      [pay vi d.remainingTreasuryCents],
      [pay vi d.viGrantExcessCents],
      [ok (x.spirit && d.qualifiesProduction)],
      [ok (pr && !x.spirit && d.qualifiesProduction)],
      [ok (pr && !x.spirit && d.qualifiesProduction)],
      [val (pr && !x.spirit) x.localMaterials],
      [val (pr && !x.spirit) x.directProcessing],
      [ratioIf (pr && !x.spirit) x.valueAtEntry 2],
      [pay (x.specialSubsidy && (x.differentKind || x.largerAmount) && !x.spirit) 0],
      [pay (x.specialSubsidy && (x.differentKind || x.largerAmount) && !x.spirit) 0],
      [ok (x.specialSubsidy && x.differentKind)],
      [ok (x.specialSubsidy && x.largerAmount)],
      [pay (x.specialSubsidy && (x.differentKind || x.largerAmount) && !x.spirit) 0],
      [val (pr && !x.spirit) x.directProcessing],
      [pay third d.transferCents],
      [checkIf third "Regulated island split"],
      [ok x.qualifiesRum],
      [ok (imported && x.qualifiesRum)],
      [pay x.spirit d.coverRateCents],
      [pay x.spirit (rumCoverLimit x.arrival)],
      [pay x.spirit 1350]],
     List.replicate 4 [pay d.nonbeverageDrawbackRateBase.isSome d.coverRateCents],
     [[pay d.nonbeverageDrawbackRateBase.isSome 0]],
     List.replicate 3 [pay (pr || vi || third) d.transferCents],
     [[pay x.spirit x.collectedIgnoring5001cCents, pay x.spirit x.refundableIgnoring5001c4Cents]]]

def islandDestinationRows (x : IslandExport) : TradeRows :=
  let pay (b : Bool) (n : Nat) := ratioIf b n 100

  [[pay (x.area == .puertoRico && x.usManufacture) x.localEquivalentCents],
   [pay (x.area == .virginIslands) x.localEquivalentCents],
   [traceIf (x.area != .northernMarianas) "US excise exemption"],
   [pay (x.area != .northernMarianas && x.paidDrawbackAllowed) x.federalPaidCents],
   [checkIf (x.area == .guam) "48 USC 1421h"]]

def islandIncomeAccountRows (x : IslandBalance) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let a := x.area != .puertoRico

  [[valueIf (a && x.resident931Or932c) ((x.collections : Int)-x.credits-x.refunds)],
   [ok a],
   [valueIf (a && x.resident931Or932c) ((x.collections : Int)-x.credits-x.refunds)],
   [ok a],
   [valueIf a (treasuryIncome x)],
   [val a x.stationedExemptWithheld],
   [val a x.stationedExemptWithheld],
   [val (a && !x.resident931Or932c) x.federalEmployeeOtherWithheld],
   [checkIf a "US-source rebate and information regulations"]]

def islandReferenceRows (x : Fin 4) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.val < 2)],
   [checkIf (x.val == 0) "Ch. 2"],
   [checkIf (x.val == 1) "Ch. 21"],
   [ok (x.val ≥ 2)],
   [checkIf (x.val == 2) "§931"],
   [checkIf (x.val == 3) "§933"]]

inductive IslandAccountsQuestion where
  | islandAssessment (facts : IslandJurisdiction)
  | rumRemittance (facts : RumEntry)
  | islandDestination (facts : IslandExport)
  | islandIncomeAccount (facts : IslandBalance)
  | islandReference (facts : Fin 4)
  deriving Repr, ToJson, FromJson

def islandAccountsPlan : IslandAccountsQuestion → Plan TradeEffect
  | .islandAssessment x => ⟨"US:7651",islandAssessmentRows x⟩
  | .rumRemittance x => ⟨"US:7652",rumRemittanceRows x⟩
  | .islandDestination x => ⟨"US:7653",islandDestinationRows x⟩
  | .islandIncomeAccount x => ⟨"US:7654",islandIncomeAccountRows x⟩
  | .islandReference x => ⟨"US:7655",islandReferenceRows x⟩

abbrev islandAccountsRule := readPlan islandAccountsPlan
theorem islandAccounts_cases (k : String) (x : IslandAccountsQuestion) (v : Judgments TradeEffect) :
    resolve (islandAccountsRule k) x = some v ↔ permits (islandAccountsRule k) x v :=
  prescribed_effect _ _ _

def islandAccountsAnswer (x : IslandAccountsQuestion) :=
  some (match x with
    | .islandAssessment q => islandAssessmentValue q
    | .rumRemittance q => rumRemittanceValue q
    | .islandDestination q => islandDestinationValue q
    | .islandIncomeAccount q => islandIncomeAccountValue q
    | .islandReference q => islandReferenceValue q)

def islandAccountsCalcRule (k : String) (x : IslandAccountsQuestion) : Option (Resolution IslandSettlement) := do
  let ok : Bool := match x with
    | .islandAssessment _ => k == "US:7651"
    | .rumRemittance _ => k == "US:7652"
    | .islandDestination _ => k == "US:7653"
    | .islandIncomeAccount _ => k == "US:7654"
    | .islandReference _ => k == "US:7655"
  guard ok
  let r ← islandAccountsAnswer x
  return .onlyWhen true r r

theorem islandAccountsCalc_exact (k : String) (x : IslandAccountsQuestion) (r : IslandSettlement) :
    resolve (islandAccountsCalcRule k) x = some r ↔ permits (islandAccountsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
