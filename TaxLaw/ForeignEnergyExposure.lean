import TaxLaw.MarketEntries
import TaxLaw.CleanPlantElection
import TaxLaw.ProductionAndSaleOfParts

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
inductive SpecifiedGround where
  | ofConcern | listedMilitary | forcedLabor | defense154 | coveredGovernment | agency | coveredNational | establishedBusiness
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ControlContract where
  | timingParts | timingGeneration | partPurchaser | energyPurchaser | dataAccess | exclusiveOperation | licenseSourcing | licenseOperation | limits | intellectualDataMissing
  deriving Repr, DecidableEq, ToJson, FromJson

inductive CapitalMarket where
  | unlisted | nationalExchange | nationalSystem | allowedThird
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ProtectedProduct where
  | facility | storage | solar | wind | inverter | battery | mineral
  deriving Repr, DecidableEq, ToJson, FromJson

structure ForeignPosition where
  grounds : List SpecifiedGround := []
  market : CapitalMarket := .unlisted
  coveredMarket : Bool := false
  usNationalOrLpr : Bool := false
  publiclyOwnedBps : Nat := 0
  controllerBps : Nat := 0
  reportableListedControlBps : Nat := 0
  reportableForeignControlBps : Nat := 0
  appointOfficer : Bool := false
  singleBps : Nat := 0
  aggregateBps : Nat := 0
  debtBps : Nat := 0
  priorYearPaymentForAsset : Bool := false
  controls : List ControlContract := []
  licenseEntered : Option Date := none
  royaltiesMonths : Nat := 0
  compelledServiceMonths : Nat := 0
  bonaFideSale : Bool := false
  reversion : Bool := false
  otherUnderGuidance : Bool := false
  deriving Repr,ToJson,FromJson

structure AssistanceCost where
  total : Nat
  foreign : Nat
  knowledgePFE : Bool := false
  electionBinding : Option Date := none
  constituent : Bool := false
  interimCertification : Bool := false
  certificateVerified : Bool := false
  knowledgeFalse : Bool := false
  retentionYears : Nat := 0
  deriving Repr,ToJson,FromJson

structure SupplyChain where
  starts : Date
  ends : Date
  status : ForeignPosition := {}
  firstAffectedYear : Bool := false
  asset : ProtectedProduct := .facility
  construction : Date := ⟨2025,1,1⟩
  serviceOrSale : Date := ⟨2025,12,31⟩
  windOrSolar : Bool := false
  special45X : Bool := false
  costs : List AssistanceCost := []
  finalTables : Option Date := none
  approvedMineralPercent : Nat := 0
  generation : Option CleanPlant := none
  eligibleComponent : Option ComponentSale := none
  attributedHoldingsAndAllDirectCostsVerified : Bool := false
  deriving Repr,ToJson,FromJson

def pfeRules (x : SupplyChain) := decide (x.starts.stamp > 20250704)
def tradedForeign (s : ForeignPosition) :=
  s.market != .unlisted && !(s.market == .allowedThird && s.coveredMarket)
def publicDebtRule (s : ForeignPosition) := tradedForeign s || s.publiclyOwnedBps ≥ 8000
def controllingShares (s : ForeignPosition) :=
  if tradedForeign s then max s.reportableListedControlBps s.reportableForeignControlBps else s.controllerBps
def controlsEntity (s : ForeignPosition) :=
  s.grounds.any (fun v => [SpecifiedGround.coveredGovernment,.agency,.establishedBusiness].contains v ||
    (v == .coveredNational && !s.usNationalOrLpr)) || controllingShares s > 5000
def listedPFE (s : ForeignPosition) :=
  controlsEntity s || s.grounds.any (fun v =>
    [SpecifiedGround.ofConcern,.listedMilitary,.forcedLabor,.defense154].contains v)
def excessiveForeignDebt (s : ForeignPosition) : Bool :=
  if publicDebtRule s then s.debtBps > 1500 else s.debtBps ≥ 1500
def capitalInfluence (s : ForeignPosition) :=
  s.appointOfficer || s.singleBps ≥ 2500 || s.aggregateBps ≥ 4000 || excessiveForeignDebt s
def ordinaryControl (s : ForeignPosition) :=
  s.controls.any (fun c => [ControlContract.timingParts,.timingGeneration,.partPurchaser,
    .energyPurchaser,.dataAccess,.exclusiveOperation].contains c)
def licenseControls (s : ForeignPosition) :=
  (!s.bonaFideSale || s.reversion) && s.licenseEntered.any (fun d => d.stamp ≥ 20250704 ||
    s.royaltiesMonths > 120 || s.compelledServiceMonths > 24 ||
    s.controls.any (fun c => [ControlContract.licenseSourcing,.licenseOperation,.limits,.intellectualDataMissing].contains c))
def assetControl (s : ForeignPosition) :=
  s.priorYearPaymentForAsset && (ordinaryControl s || licenseControls s || s.otherUnderGuidance)
def powerProject (a : ProtectedProduct) := a == .facility || a == .storage
def costYear (x : SupplyChain) :=
  if powerProject x.asset then x.construction.year else x.serviceOrSale.year
def ratioThreshold (x : SupplyChain) : Option Nat := do
  let y := costYear x
  guard (pfeRules x && y ≥ 2026)
  let elapsed := min 4 (y-2026)
  match x.asset with
  | .facility => some (40+5*elapsed)
  | .storage => some (55+5*elapsed)
  | .inverter => some (50+5*elapsed)
  | .solar => some (min 85 (50+10*elapsed))
  | .wind => if y < 2028 then some (85+5*elapsed) else none
  | .battery => some (60+5*elapsed+(if y ≥ 2029 then 5 else 0))
  | .mineral =>
    let floor := if y < 2030 then 0 else if y == 2030 then 25 else min 50 (30+10*(y-2031))
    some (max x.approvedMineralPercent floor)
def heldProcurement (x : SupplyChain) (p : AssistanceCost) :=
  p.electionBinding.any (fun d => d.stamp < 20250616) &&
    (if p.constituent then x.serviceOrSale.year < (if x.special45X then 2027 else 2030)
     else powerProject x.asset && x.construction.stamp < 20250801 &&
       x.serviceOrSale.year < (if x.windOrSolar then 2028 else 2030))
def interimAllowed (x : SupplyChain) :=
  x.finalTables.all (fun t =>
    if powerProject x.asset then x.construction.stamp ≤ (California.Statute.plusDays 60 t).stamp
    else x.serviceOrSale.stamp < t.stamp)
def pfeEvidence (x : SupplyChain) (p : AssistanceCost) :=
  p.knowledgePFE || !p.interimCertification ||
    (interimAllowed x && p.certificateVerified && !p.knowledgeFalse && p.retentionYears ≥ 6)
def materialCosts (x : SupplyChain) := x.costs.filter (fun p => !heldProcurement x p)
def foreignCost (p : AssistanceCost) := if p.knowledgePFE then p.total else p.foreign
def foreignClass (c : Production.Component) : ProtectedProduct :=
  if windPart c then .wind else if solarPart c then .solar
  else if c == .mineral || c == .cokingCoal then .mineral
  else if [Production.Component.electrode,.cell,.moduleWith,.moduleWithout].contains c then .battery
  else .inverter

structure PFEResult where
  listDate : Date
  specified : Bool
  influenced : Bool
  controlOfAsset : Bool
  threshold : Option Nat
  foreign : Nat
  total : Nat
  excluded : Nat
  material : Option Bool
  creditAmount : Option Nat
  deriving Repr,DecidableEq,ToJson
def pfeExposure (x : SupplyChain) : PFEResult :=
  let s := x.status
  let active := pfeRules x
  let costs := materialCosts x
  let n := (costs.map AssistanceCost.total).sum
  let bad := (costs.map foreignCost).sum
  let threshold := ratioThreshold x
  let material := if n > 0 && costs.all (pfeEvidence x) then
    threshold.map (fun t => decide (100*(n-bad) < t*n)) else none
  ⟨if x.firstAffectedYear then x.starts else x.ends,active && listedPFE s,
    active && capitalInfluence s,active && assetControl s,threshold,bad,n,
    (x.costs.map AssistanceCost.total).sum-n,material,none⟩
def receiptAfterScreen (x : SupplyChain) (b : PFEResult) : Option Nat := do
  guard (b.threshold.isNone || b.material.isSome)
  match x.generation,x.eligibleComponent with
  | some p, none =>
    guard (powerProject x.asset && plantKnown p && p.yearBegins == x.starts &&
      p.labor.began == x.construction && p.service == x.serviceOrSale &&
      (p.technology == .storage) == (x.asset == .storage))
    let q := {p with
      specifiedForeign := b.specified, foreignInfluencedExcludingEffectiveControl := b.influenced
      effectiveControlLinkedToThisFacility := b.controlOfAsset, materialAssistance := b.material.getD false}
    return cleanPTC q + cleanITC q
  | none, some p =>
    guard (x.special45X && saleKnown p && p.yearBegan == x.starts && p.sold == x.serviceOrSale &&
      foreignClass (componentClass p.item) == x.asset)
    let q := {p with
      specifiedForeign := b.specified, influencedWithoutControlTest := b.influenced
      componentSubjectToControlTest := b.controlOfAsset, materialAssistanceUnderSpecial45XTest := b.material.getD false}
    return componentCredit q
  | _,_ => none
def screenSupplier (x : SupplyChain) : Option PFEResult := do
  let s := x.status
  guard (x.attributedHoldingsAndAllDirectCostsVerified && x.starts.valid && x.ends.valid &&
    x.starts.stamp ≤ x.ends.stamp && x.construction.valid && x.serviceOrSale.valid &&
    x.finalTables.all (·.valid) && x.approvedMineralPercent ≤ 100 && s.licenseEntered.all (·.valid) &&
    s.singleBps ≤ s.aggregateBps && s.aggregateBps ≤ 10000 && s.debtBps ≤ 10000 &&
    controllingShares s ≤ 10000 && s.publiclyOwnedBps ≤ 10000 &&
    x.costs.all (fun p => p.foreign ≤ p.total && p.electionBinding.all (·.valid)))
  let r := pfeExposure x
  return {r with creditAmount := receiptAfterScreen x r}
def supplyPlant (foreignCostAmount : Nat) : SupplyChain :=
  {starts := ⟨2026,1,1⟩, ends := ⟨2026,12,31⟩,firstAffectedYear := true,
    construction := ⟨2026,3,1⟩, serviceOrSale := ⟨2026,11,20⟩,
    costs := [{total := 100,foreign := foreignCostAmount}],attributedHoldingsAndAllDirectCostsVerified := true}

def prohibitedSourceRows (e : Option SupplyChain) : TradeRows :=
  let x := e.getD (supplyPlant 0)
  let v := pfeExposure x
  let s := x.status
  let a := e.isSome && pfeRules x
  let ok (b : Bool) := traceIf (a && b) "Applicable"
  let listed (t : SpecifiedGround) := ok (s.grounds.contains t)
  let term (t : ControlContract) := ok (s.controls.contains t)
  let power := powerProject x.asset
  let traded := publicDebtRule s
  let ready := a && v.threshold.isSome
  let year := costYear x
  let threshold := v.threshold.getD 0
  let index := min 4 (year-(if x.asset == .mineral then 2029 else 2026))
  let pct (p : ProtectedProduct) := countIf (ready && x.asset == p) threshold
  let which (p : ProtectedProduct) (k : Nat) := countIf (ready && x.asset == p && index == k) threshold
  let share (c : Bool) := ratioIf (ready && c && v.material.isSome) (100*(v.total-v.foreign) : Nat) v.total
  let costs := materialCosts x
  let reliant := costs.any (fun p => p.interimCertification && !p.knowledgePFE && pfeEvidence x p)
  let dollars (c : Bool) (n : Nat) := valueIf (a && c) n

  List.flatten
    [[[ok (v.specified || v.influenced || v.controlOfAsset)],
      [dateIf a x.ends],
      [dateIf (a && x.firstAffectedYear) v.listDate],
      [ok v.specified],
      [listed .ofConcern],
      [listed .listedMilitary],
      [listed .forcedLabor],
      [listed .defense154],
      [ok (controlsEntity s)],
      [ok (controlsEntity s)],
      [listed .coveredGovernment],
      [listed .agency],
      [ok (s.grounds.contains .coveredNational && !s.usNationalOrLpr)],
      [listed .establishedBusiness],
      [ok (controllingShares s > 5000)],
      [ok (v.influenced || v.controlOfAsset)],
      [ok (v.influenced && !traded)],
      [ok (!traded && s.appointOfficer)],
      [ok (!traded && s.singleBps ≥ 2500)],
      [ok (!traded && s.aggregateBps ≥ 4000)],
      [ok (!traded && excessiveForeignDebt s)],
      [ok v.controlOfAsset],
      [ok (v.controlOfAsset && power)],
      [ok (v.controlOfAsset && !power)],
      [ok (v.controlOfAsset && x.asset == .mineral)],
      [ok (v.controlOfAsset && !power && x.asset != .mineral)],
      [ok v.controlOfAsset],
      [ok s.otherUnderGuidance],
      [ok (ordinaryControl s)],
      [term .timingParts],
      [term .timingGeneration],
      [term .partPurchaser],
      [term .energyPurchaser],
      [term .dataAccess],
      [term .exclusiveOperation],
      [ok (licenseControls s)],
      [term .licenseSourcing],
      [term .licenseOperation],
      [term .limits],
      [ok (s.royaltiesMonths > 120)],
      [ok (s.compelledServiceMonths > 24)],
      [term .intellectualDataMissing],
      [ok (s.licenseEntered.any (fun d => d.stamp ≥ 20250704))],
      [ok (s.bonaFideSale && !s.reversion)],
      [ok s.reversion],
      [ok s.priorYearPaymentForAsset],
      [ok s.priorYearPaymentForAsset],
      [dateIf a ⟨2026,12,31⟩],
      [ok (tradedForeign s)],
      [ok (s.market == .nationalExchange)],
      [ok (s.market == .nationalSystem)],
      [ok (s.market == .allowedThird && !s.coveredMarket)],
      [ok traded],
      [ok (tradedForeign s)],
      [ok (s.publiclyOwnedBps ≥ 8000)]],
     List.replicate 3 [ok s.coveredMarket],
     [[ok (tradedForeign s && controllingShares s > 5000)],
      [ok (tradedForeign s && s.reportableListedControlBps > 5000)],
      [ok (tradedForeign s && s.reportableForeignControlBps > 5000)],
      [ok (traded && v.influenced)],
      [ok (traded && v.influenced)],
      [ok (traded && s.appointOfficer)],
      [ok (traded && s.singleBps ≥ 2500)],
      [ok (traded && s.aggregateBps ≥ 4000)],
      [ok (traded && excessiveForeignDebt s)]],
     List.replicate 4 [ok s.appointOfficer],
     List.replicate 4 [countIf a (controllingShares s)],
     [[checkIf a "Verify §318(a)(2) attribution and related parties"],
      [checkIf a "Verify §318(a)(2) attribution and related parties"],
      [ok (x.asset == .mineral)],
      [ok (controlsEntity s)],
      [ok (!power)],
      [ok (x.asset == .storage)]],
     List.replicate 3 [ok (x.asset == .facility)],
     [[checkIf a "Verify §318(a)(2) attribution and related parties"],
      [dateIf (a && power) x.construction],
      [checkIf a "Apply Treasury guidance"],
      [ok (v.material == some true)],
      [ok (power && v.material == some true)],
      [ok (!power && v.material == some true)],
      [countIf (ready && power) threshold],
      [pct .facility],
      [which .facility 0],
      [which .facility 1],
      [which .facility 2],
      [which .facility 3],
      [which .facility 4],
      [pct .storage],
      [which .storage 0],
      [which .storage 1],
      [which .storage 2],
      [which .storage 3],
      [which .storage 4],
      [countIf (ready && !power) threshold],
      [pct .solar],
      [which .solar 0],
      [which .solar 1],
      [which .solar 2],
      [which .solar 3],
      [which .solar 4],
      [pct .wind],
      [which .wind 0],
      [which .wind 1],
      [pct .inverter],
      [which .inverter 0],
      [which .inverter 1],
      [which .inverter 2],
      [which .inverter 3],
      [which .inverter 4],
      [pct .battery],
      [which .battery 0],
      [which .battery 1],
      [which .battery 2],
      [which .battery 3],
      [which .battery 4],
      [pct .mineral],
      [which .mineral 0],
      [which .mineral 1],
      [which .mineral 2],
      [which .mineral 3],
      [which .mineral 4],
      [dateIf (a && x.asset == .mineral) ⟨2027,12,31⟩]],
     List.replicate 6 [countIf (a && x.approvedMineralPercent > 0 && x.asset == .mineral) threshold],
     [[share power],
      [share power],
      [dollars power v.total]],
     List.replicate 3 [dollars power v.foreign],
     [[dollars power v.total],
      [share (!power)],
      [share (!power)],
      [dollars (!power) v.total],
      [dollars (!power) v.foreign],
      [dollars (!power) v.total],
      [dateIf a ⟨2026,12,31⟩],
      [ok x.finalTables.isSome],
      [ok x.finalTables.isSome],
      [share true],
      [ok (interimAllowed x)],
      [ok (interimAllowed x)]],
     List.replicate 3 [ok reliant],
     [[ok (costs.any (·.knowledgePFE))],
      [ok (costs.any (·.knowledgePFE))],
      [ok (costs.any (·.knowledgeFalse))]],
     List.replicate 5 [ok reliant],
     [[countIf (a && reliant) 6],
      [ok reliant],
      [ok reliant],
      [dollars (reliant && !power) v.total],
      [dollars (reliant && power) v.total],
      [dollars (v.excluded > 0) v.excluded],
      [dollars (v.excluded > 0) v.excluded],
      [ok (x.costs.any (fun c => !c.constituent && heldProcurement x c))],
      [ok (x.costs.any (fun c => c.constituent && heldProcurement x c))],
      [dollars (v.excluded > 0) v.excluded]],
     List.replicate 4 [checkIf a "Review stockpiling and indirect sourcing"],
     List.replicate 3 [ok (!power)],
     [[ok (x.asset == .storage)]],
     List.replicate 3 [ok power],
     List.replicate 3 [ok (x.asset == .facility)],
     [[ok (x.asset == .facility && x.generation.isSome)],
      [dateIf (a && power) x.construction]],
     List.replicate 3 [checkIf a "Identify products and allocate costs by facility"]]

end TaxLaw.BusinessCreditsLaw
