import TaxLaw.MarketEntries
import TaxLaw.LandOrGoods
import TaxLaw.AssetsSoldAsAUnit
import TaxLaw.LocalRollAndCalendar
import TaxLaw.TaxesAtDefault
import TaxLaw.RepairAndPay
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace AssessedBaseJson
deriving instance ToJson, FromJson for BaseYear.Event
deriving instance Repr, ToJson, FromJson for BaseYear.Original, BaseYear.Change
deriving instance Repr, ToJson for BaseYear.OriginalResult, BaseYear.Entry
end AssessedBaseJson

/-- Keep the exact relative-value allocation. Round to cents only at the base-year entry. -/
def purchasedItemValue (p : Parcel.Portfolio) (index : Nat) : Option (Nat × Nat) := do
  let total := Parcel.portfolioValue p
  guard (p.multipleParcelsOtherRulesAndIntangiblesSeparated && total > 0)
  let item ← p.independentlyAppraisedAmounts[index]?
  guard (Parcel.isParcel item.1)
  let amount ← (RealEstateLaw.unitPrices p)[index]?
  return (amount,total)

structure AssessedPropertyRecord where
  selected : Nat := 0
  unreflectedPublicValue : Nat := 0
  enterpriseValuation : Nat := 0
  businessIntangible : Nat := 0
  exclusiveRights : Nat := 0
  otherIntangibles : Nat := 0
  discoveredValue : Nat := 0
  fiscalStart : Nat := 0
  levyPerHundredCents : Nat := 0
  defaultLiens : Nat := 0
  unreflectedProved : Bool := false
  possessoryLease : Bool := false
  attributesConsidered : Bool := false
  necessaryRightsAssumed : Bool := false
  unitedStatesDocument : Bool := false
  homePortOnDocument : Bool := false
  caTerritory : Bool := false
  seaResources : Bool := false
  researchDetermination : Bool := false
  titleDocument : Bool := false
  currentRealLien : Bool := false
  legallyInDefault : Bool := false
  declared : Bool := false
  removed : Bool := false
  salePower : Bool := false
  technicalRollConsent : Bool := false
  boardApproval : Bool := false
  allFactsRecorded : Bool := false
  publicView : Bool := false
  continuingBaseCents : Option Nat := none
  currentComponentMarketCents : Option Nat := none
  indices : List BaseYear.Annual := []
  otherDefaultTaxes : List Parcel.Delinquent := []
  asset : Option Parcel.Asset := none
  sale : Option Parcel.Portfolio := none
  stock : Option Parcel.Stock := none
  vessel : Option Parcel.Craft := none
  part : Option Parcel.Part := none
  original : Option BaseYear.Original := none
  change : Option BaseYear.Change := none
  roll : Option RealEstateLaw.Allocation := none
  deriving Repr, FromJson, ToJson

structure ValuationAndDefault where
  contingentInForce : Bool
  realty : Bool
  improvements : Bool
  personal : Bool
  pricePresumed : Bool
  allocatedPrice : Option (Nat × Nat)
  selectedCents : Option Nat
  unitWithoutIntangible : Option Nat
  priorDecision : Option BaseYear.OriginalResult
  baseEntry : Option BaseYear.Entry
  selectedBaseCents : Option Nat
  indexedCents : Option Nat
  ordinarilyAssessedCents : Option Nat
  inventory : Bool
  presumedPriorLien : Option Nat
  exempt212 : Bool
  documented : Bool
  unitedStatesVessel : Bool
  defaulted : Bool
  additionalUnpaid : Nat
  totalDefaultLiens : Nat
  unsecured : Option Bool
  paperless : Bool
  ratioPercent : Nat
  levyPPM : Nat
  deriving Repr, DecidableEq, ToJson

def classifyLevy (x : AssessedPropertyRecord) : ValuationAndDefault :=
  let lateVersion := Parcel.active88 true
  let real := x.asset.any Parcel.real
  let improvement := x.asset.any (fun z => z.privateOwnershipPossible && Parcel.improved z.category)
  let sale := (x.sale.filter (fun _ => !x.possessoryLease)).map (fun p => {p with
      statutoryPurchaseDollars := p.statutoryPurchaseDollars + if x.unreflectedProved then x.unreflectedPublicValue else 0})
  let proportion := sale.bind fun p => purchasedItemValue p x.selected
  let amount := proportion.map fun (a,b) => (100*a+b/2)/b
  let event := x.change.bind fun c => do
    guard (c.post1975Lien && c.date > 19750301 && c.date ≤ c.nextLien)
    let value ← if c.event == .purchaseOrChange && x.sale.isSome && !x.possessoryLease
      then amount else some c.fullChanged
    return BaseYear.enter {c with fullChanged := value}
  let first := x.original.map BaseYear.historical
  let previous := first.bind fun r =>
    match r with
    | .fixed a | .escapedUse1975ComparableEvidenceIndexAndAddOnDiscovery a | .fixOnRollBeingPreparedNoEscape a _ => some a
    | .noAuthorityToReviseHere => none
  let basis := if x.change.isSome then event.bind (·.newBaseForPart) else x.continuingBaseCents.orElse (fun _ => previous)
  let factored := basis.bind fun b => BaseYear.compound b x.indices
  let value := factored.map fun b => min b (x.currentComponentMarketCents.getD b)
  let exempt := x.businessIntangible+x.exclusiveRights+x.otherIntangibles
  let ratio := Parcel.ratio x.fiscalStart
  let liens := (x.otherDefaultTaxes.map Parcel.alsoDue).sum
  let defaulted := x.currentRealLien && x.legallyInDefault && x.declared && !x.removed
  let unsecured := x.roll.bind (fun r => RealEstateLaw.enrollAssessment "134" (.classification r))
  { contingentInForce := lateVersion
    realty := real
    improvements := improvement
    personal := x.asset.any (·.privateOwnershipPossible) && !real
    pricePresumed := sale.any Parcel.presumed
    allocatedPrice := proportion
    selectedCents := amount
    unitWithoutIntangible := if exempt ≤ x.enterpriseValuation then some (x.enterpriseValuation-exempt) else none
    priorDecision := first
    baseEntry := event
    selectedBaseCents := basis
    indexedCents := factored
    ordinarilyAssessedCents := value
    inventory := x.stock.any Parcel.inventory
    presumedPriorLien := (x.stock.filter fun q => q.notReported441 && q.mayNotBeLegallySoldOrLeasedInState).map (fun _ => x.discoveredValue)
    exempt212 := x.part.any Parcel.intangibleOrFinancial
    documented := x.vessel.any Parcel.documented
    unitedStatesVessel := x.vessel.any (fun t => Parcel.documented t && x.unitedStatesDocument && !t.documentedUSYacht)
    defaulted := defaulted
    additionalUnpaid := liens
    totalDefaultLiens := if defaulted then x.defaultLiens+liens else 0
    unsecured := unsecured.map (fun r => r.result == .unsecuredProperty true)
    paperless := x.technicalRollConsent && x.boardApproval && x.allFactsRecorded && x.publicView
    ratioPercent := ratio
    levyPPM := ratio*x.levyPerHundredCents }

def applyClassifyLevy (x : AssessedPropertyRecord) := some (classifyLevy x)
def assessedParcel (rebut : Bool) : AssessedPropertyRecord :=
  {asset := some ⟨true,.landRight,false⟩,
   sale := some ⟨true,true,rebut,900000,[(.acquiredParcel,300000),(.acquiredParcel,400000),(.enterpriseIntangible,300000)],true⟩,
   change := some ⟨true,.purchaseOrChange,20240501,20250101,0,0⟩,
   fiscalStart := 2025, levyPerHundredCents := 100, indices := [⟨20250101,.october,10000,10300⟩]}

theorem constitutional_condition_failed (x : AssessedPropertyRecord) :
    (classifyLevy x).contingentInForce = false := rfl

theorem mixed_asset_rebuttal_and_inflation :
    (classifyLevy (assessedParcel false)).selectedBaseCents = some 27000000 ∧
    (classifyLevy (assessedParcel true)).indexedCents = some 30600000 ∧
    (classifyLevy (assessedParcel false)).levyPPM = 10000 := by decide +kernel

def assetBase104Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"
  let land := x.asset.any (fun z => z.category == .landRight)

  [[ok v.realty],
   [ok (v.realty && land)],
   [ok (v.realty && !land && !v.improvements)],
   [ok v.improvements]]

def assetBase110Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[centProjection v.ordinarilyAssessedCents (fun z => z)],
   [fractionProjection v.allocatedPrice (fun (n,d) => (n,d))],
   [ok v.pricePresumed],
   [cashProjection v.unitWithoutIntangible (fun z => z)],
   [val true x.businessIntangible],
   [val true x.otherIntangibles],
   [val true x.exclusiveRights],
   [ok x.necessaryRightsAssumed],
   [ok x.attributesConsidered]]

def assetBase123Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val v.defaulted v.totalDefaultLiens],
   [val v.defaulted x.defaultLiens],
   [val v.defaulted v.additionalUnpaid]]

def assetBase126Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.defaulted],
   [ok v.defaulted],
   [ok x.declared],
   [ok (v.defaulted && x.salePower)]]

def assetBase129Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.inventory],
   [cashProjection v.presumedPriorLien (fun z => z)],
   [ok (x.stock.any (fun z => v.inventory && z.licensedContractorNotYetInRealty))]]

def assetBase130Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.vessel.any (fun z => Parcel.boat z))],
   [ok v.documented],
   [ok v.unitedStatesVessel],
   [ok (v.documented && x.homePortOnDocument)],
   [ok x.titleDocument],
   [ok x.caTerritory],
   [ok x.seaResources],
   [ok (x.vessel.any (fun z => Parcel.boat z && x.researchDetermination))]]

def assetBase134Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.unsecured.any (fun z => z))],
   [ok (x.roll.any (fun z => !z.taxesSecuredBySufficientRealLien))],
   [ok (x.roll.any (fun z => z.acquiredAfterLienByPublicEntityAndTransferRequired5081))]]

def assetBase135Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x

  [[ratioIf true v.ratioPercent 100],
   [ratioIf true x.levyPerHundredCents 10000],
   [ratioIf true v.levyPPM 1000000],
   [ratioIf true v.levyPPM 2500]]

def assetBase212Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"
  let financial := x.part.any (fun z => match z with | .listedFinancialInstrument => true | _ => false)
  let cash := x.part.any (fun z => match z with | .cash b => b | _ => false)

  [[ok financial],
   [ok cash],
   [ok (v.exempt212 && !financial && !cash), cashProjection v.unitWithoutIntangible Int.ofNat]]

def assetBase105ARows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"
  let affixed := x.asset.any (fun z => z.category == .buildingStructureFixtureFenceOnLand)
  let current := !v.contingentInForce

  [[ok (current && v.improvements)],
   [ok (current && v.improvements && affixed)],
   [ok (current && v.improvements && !affixed)],
   [ok current]]

def assetBase105BRows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"
  let affixed := x.asset.any (fun z => z.category == .buildingStructureFixtureFenceOnLand)
  let current := !v.contingentInForce
  let conditioned := v.contingentInForce

  [[ok (conditioned && v.improvements)],
   [ok (conditioned && affixed)],
   [ok (conditioned && v.improvements && !affixed)],
   [traceIf current "Proposition 15 failed. Section 88 condition unmet"]]

def assetBase106ARows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"
  let current := !v.contingentInForce

  [[ok (current && v.personal)],
   [ok current]]

def assetBase106BRows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"
  let current := !v.contingentInForce
  let conditioned := v.contingentInForce

  [[ok (conditioned && v.personal)],
   [traceIf current "Proposition 15 failed. Section 88 condition unmet"]]

def assetBase109_6Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.technicalRollConsent && x.boardApproval)],
   [ok v.paperless],
   [ok x.publicView]]

def assetBase110_1Rows (x : AssessedPropertyRecord) : TradeRows :=
  let v := classifyLevy x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let event (k : BaseYear.Event) := num ((x.change.filter fun z => z.event == k).map (·.date))

  [[centProjection v.selectedBaseCents (fun z => z)],
   [dateIf x.original.isSome ⟨1975,3,1⟩],
   [ok v.baseEntry.isSome],
   [event .purchaseOrChange],
   [event .progressAtLien, event .completion],
   [ok (v.baseEntry.any (fun z => z.reappraiseProgressNextLienIfIncomplete))],
   [num (x.original.map (fun z => BaseYear.revisionLimit z))],
   [ok (x.original.any (fun z => z.periodic405point5))],
   [ok (x.original.any (fun z => BaseYear.reappraised z))],
   [centProjection v.indexedCents (fun z => z)]]

def assessedAssetCalcRule (k : String) (x : AssessedPropertyRecord) : Option (Resolution ValuationAndDefault) := do
  guard (["CA:104@RTC104.1939154","CA:110@RTC110.19987831","CA:123@RTC123.19849881","CA:126@RTC126.19849881.5","CA:129@RTC129.198614206","CA:130@RTC130.1975224","CA:134@RTC134.197931","CA:135@RTC135.19781207","CA:212@RTC212.19954986","CA:105@RTC105.2020583","CA:105@RTC105.2020584","CA:106@RTC106.2020585","CA:106@RTC106.2020586","CA:109.6@RTC109.6.1972776","CA:110.1@RTC110.1.2017804"].contains k)
  let r ← applyClassifyLevy x
  return .onlyWhen true r r

theorem assessedAssetCalc_exact (k : String) (x : AssessedPropertyRecord) (r : ValuationAndDefault) :
    resolve (assessedAssetCalcRule k) x = some r ↔ permits (assessedAssetCalcRule k) x r :=
  prescribed_effect _ _ _

inductive AssessedAssetQuestion where
  | assetBase104 (facts : AssessedPropertyRecord)
  | assetBase110 (facts : AssessedPropertyRecord)
  | assetBase123 (facts : AssessedPropertyRecord)
  | assetBase126 (facts : AssessedPropertyRecord)
  | assetBase129 (facts : AssessedPropertyRecord)
  | assetBase130 (facts : AssessedPropertyRecord)
  | assetBase134 (facts : AssessedPropertyRecord)
  | assetBase135 (facts : AssessedPropertyRecord)
  | assetBase212 (facts : AssessedPropertyRecord)
  | assetBase105A (facts : AssessedPropertyRecord)
  | assetBase105B (facts : AssessedPropertyRecord)
  | assetBase106A (facts : AssessedPropertyRecord)
  | assetBase106B (facts : AssessedPropertyRecord)
  | assetBase109_6 (facts : AssessedPropertyRecord)
  | assetBase110_1 (facts : AssessedPropertyRecord)
  deriving Repr, ToJson, FromJson

def assessedAssetPlan : AssessedAssetQuestion → Plan TradeEffect
  | .assetBase104 x => ⟨"CA:104@RTC104.1939154",assetBase104Rows x⟩
  | .assetBase110 x => ⟨"CA:110@RTC110.19987831",assetBase110Rows x⟩
  | .assetBase123 x => ⟨"CA:123@RTC123.19849881",assetBase123Rows x⟩
  | .assetBase126 x => ⟨"CA:126@RTC126.19849881.5",assetBase126Rows x⟩
  | .assetBase129 x => ⟨"CA:129@RTC129.198614206",assetBase129Rows x⟩
  | .assetBase130 x => ⟨"CA:130@RTC130.1975224",assetBase130Rows x⟩
  | .assetBase134 x => ⟨"CA:134@RTC134.197931",assetBase134Rows x⟩
  | .assetBase135 x => ⟨"CA:135@RTC135.19781207",assetBase135Rows x⟩
  | .assetBase212 x => ⟨"CA:212@RTC212.19954986",assetBase212Rows x⟩
  | .assetBase105A x => ⟨"CA:105@RTC105.2020583",assetBase105ARows x⟩
  | .assetBase105B x => ⟨"CA:105@RTC105.2020584",assetBase105BRows x⟩
  | .assetBase106A x => ⟨"CA:106@RTC106.2020585",assetBase106ARows x⟩
  | .assetBase106B x => ⟨"CA:106@RTC106.2020586",assetBase106BRows x⟩
  | .assetBase109_6 x => ⟨"CA:109.6@RTC109.6.1972776",assetBase109_6Rows x⟩
  | .assetBase110_1 x => ⟨"CA:110.1@RTC110.1.2017804",assetBase110_1Rows x⟩

abbrev assessedAssetRule := readPlan assessedAssetPlan
theorem assessedAsset_cases (k : String) (x : AssessedAssetQuestion) (v : Judgments TradeEffect) :
    resolve (assessedAssetRule k) x = some v ↔ permits (assessedAssetRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
