import TaxLaw.MarketEntries
import TaxLaw.OilAccounts
import TaxLaw.CumulativeExtraction
import TaxLaw.TankMaintenance
import TaxLaw.ForestProceeds
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive SpillFacility where
  | none | oilWorks | terminal | pipeline | oilRail | platform | renewableProduction | renewableReceiving
  deriving Repr, DecidableEq, ToJson, FromJson
def lithiumCommunities : List String :=
  ["Bombay Beach","Brawley","Calipatria","Niland","Westmorland",
   "Bard","Calexico","Desert Shores","El Centro","Heber",
   "Holtville","Imperial","Ocotillo","Palo Verde","Salton City",
   "Salton Sea Beach","Seeley","Winterhaven","Vista Del Mar"]

structure MineralAndOilData where
  site : SpillFacility := .none
  largestTank : Nat := 0
  usableStorage : Nat := 0
  petroleumBP : Nat := 0
  cash : Nat := 0
  eligibleExpensesRefunds : Nat := 0
  countyIndex : Nat := 0
  communityDollars : Nat := 0
  reportingYear : Nat := 0
  watersRisk : Bool := false
  vessel : Bool := false
  hazardChapter : Bool := false
  farmNurseryLoggingBuilding : Bool := false
  smallDock : Bool := false
  renewableUsableLiquid : Bool := false
  producedForBlendingOrShipment : Bool := false
  firstImportedQualifiedReceipt : Bool := false
  operatesHere : Bool := false
  refinery : Bool := false
  crossBorderOilPipeline : Bool := false
  administratorFinds : Bool := false
  treasurerApproves : Bool := false
  sectionKPurposes : Bool := false
  refundBlockingKPurposes : Bool := false
  securityDraw : Bool := false
  borrowing : Bool := false
  suspended : Bool := false
  directedResume : Bool := false
  dueThisYear : Bool := false
  paymentHistoryCertified : Bool := false
  permitRegistered : Bool := false
  authenticatedElectronic : Bool := false
  emergency861or148 : Bool := false
  mineralDefined : Bool := false
  geothermal : Bool := false
  geothermalDefined : Bool := false
  separateCountyAccount : Bool := false
  annualCommunityReport : Bool := false
  imperial : Bool := false
  additionallyAffected : Bool := false
  report9795 : Bool := false
  imposedBefore2036 : Bool := false
  localExtractionStorage : Bool := false
  salesUseTax : Bool := false
  notification : Option California.Date := none
  tankDue : Option California.Date := none
  lastTwelvePayments : List Nat := []
  countyGross : List Nat := []
  community : String := ""
  oil : Option ResourceFee.Receipt := none
  harvest : Option ResourceFee.Extraction := none
  storage : Option ResourceFee.Tank := none
  deriving Repr, FromJson, ToJson

structure MineralAndOilTax where
  facility : Bool
  excluded : Bool
  renewable : Bool
  production : Bool
  receiving : Bool
  registerResponsePrevention : (Bool × Bool)
  mayResume : Bool
  notifyStop : Bool
  changeEffective : Option California.Date
  requiredRefund : Bool
  refundAllocation : Option (List Nat × Nat)
  oil : Option ResourceFee.Spill
  feeReturn : Option California.Date
  oilAnnual : Option California.Date
  lithium : Option ResourceFee.Levy
  netMineralReceipts : Nat
  countyShare : Option (Nat × Nat)
  specialShare : Option (Nat × Nat)
  minimumAffected : Option (Nat × Nat)
  meetsMinimum : Option Bool
  directImpact : Bool
  indirectImpact : Bool
  reportDue : Option California.Date
  maintenance : Option ResourceFee.Maintenance
  continuingRights : Bool
  deriving Repr, DecidableEq, ToJson

def collectMineralFees (x : MineralAndOilData) : MineralAndOilTax :=
  let renewable := x.renewableUsableLiquid && ResourceFee.blendClass x.petroleumBP == .renewable
  let prod := renewable && x.producedForBlendingOrShipment
  let receiving := renewable && x.firstImportedQualifiedReceipt
  let included := match x.site with
    | .none => false | .renewableProduction => prod | .renewableReceiving => receiving | _ => true
  let excluded := (x.vessel && x.site != .platform) || x.hazardChapter || x.smallDock ||
    (x.farmNurseryLoggingBuilding && (x.largestTank ≤ 20000 || x.usableStorage ≤ 75000))
  let common := x.refinery || x.site == .terminal
  let registration := (x.operatesHere && (common || x.crossBorderOilPipeline),
                      x.operatesHere && (common || prod || receiving))
  let needed := x.sectionKPurposes || x.securityDraw || x.borrowing
  let stop := !x.suspended && x.administratorFinds && ResourceFee.shallStop x.cash x.treasurerApproves needed
  let resume := x.suspended && x.administratorFinds && ResourceFee.mayResume x.cash needed
  let eligible := !(x.refundBlockingKPurposes || x.securityDraw || x.borrowing)
  let refund := ResourceFee.excessDue x.cash x.administratorFinds eligible x.dueThisYear
  let taxes := x.oil.bind fun p => (ResourceFee.combined p).toOption
  let oilPayer := registration.1 || registration.2 || taxes.any (fun z => z.caPreventionUnits > 0)
  let lithium := x.harvest.bind fun p => (ResourceFee.operation p).toOption
  let net := x.countyGross.sum-x.eligibleExpensesRefunds
  let county := x.countyGross[x.countyIndex]?.filter (fun _ => x.countyGross.sum > 0)
  let part (n : Nat) := county.map fun m => (n*m*net,5*x.countyGross.sum)
  let baseShare := part 4
  let minImperial := if x.imperial then baseShare.map (fun (a,b) => (3*a,10*b)) else none
  { facility := x.watersRisk && included && !excluded
    excluded := excluded
    renewable := renewable
    production := prod
    receiving := receiving
    registerResponsePrevention := registration
    mayResume := resume
    notifyStop := stop
    changeEffective := (x.notification.filter fun d => d.valid && (stop || (resume && x.directedResume))).map (fun d => Procedure.months {d with day := 1} 1)
    requiredRefund := refund
    refundAllocation := if refund && x.paymentHistoryCertified then Utilities.apportion (x.cash-54875000) x.lastTwelvePayments else none
    oil := taxes
    feeReturn := (x.oil.filter fun d => d.day.valid && oilPayer).map (fun d => Procedure.months {d.day with day := 25} 1)
    oilAnnual := (x.oil.filter fun d => d.day.valid && oilPayer).map (fun d => ⟨d.day.year+1,2,1⟩)
    lithium := lithium
    netMineralReceipts := net
    countyShare := baseShare
    specialShare := part 1
    minimumAffected := minImperial
    meetsMinimum := minImperial.map (fun (a,b) => decide (x.communityDollars*b ≥ a))
    directImpact := x.imperial && (lithiumCommunities.take 5).contains x.community
    indirectImpact := x.imperial && (lithiumCommunities.drop 5).contains x.community
    reportDue := if x.reportingYear ≥ 2027 then some ⟨x.reportingYear,4,1⟩ else none
    maintenance := x.storage.bind fun t => (ResourceFee.storage t).toOption
    continuingRights := x.imposedBefore2036 || x.tankDue.any (fun d => d.valid && d.year < 2036) }

def applyCollectMineralFees (x : MineralAndOilData) := some (collectMineralFees x)
def mineralQuarter (change : Bool) : MineralAndOilData :=
  {harvest := some (ResourceFee.producer 19999 change), oil := some (ResourceFee.received true false),
   storage := some (ResourceFee.tank 0), countyGross := [500,500], imperial := true, communityDollars := 120,
   community := "Niland", site := .oilWorks, refinery := true, watersRisk := true, operatesHere := true}

theorem cumulative_lithium_and_community_minimum :
    (collectMineralFees (mineralQuarter false)).lithium.map (·.microDollars) = some 1033000000 ∧
    (collectMineralFees (mineralQuarter true)).lithium.map (·.microDollars) = some 1652000000 ∧
    (collectMineralFees (mineralQuarter true)).meetsMinimum = some true ∧
    (collectMineralFees {mineralQuarter true with communityDollars := 119}).meetsMinimum = some false := by decide +kernel

def resourceFees46011Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let installation (s : SpillFacility) := ok (x.site == s && v.facility)

  [[ok v.facility],
   [installation .oilWorks],
   [installation .terminal],
   [installation .pipeline],
   [installation .oilRail],
   [installation .platform],
   [installation .renewableProduction],
   [installation .renewableReceiving],
   [ok v.excluded],
   [ok (x.vessel && x.site != .platform)],
   [ok x.hazardChapter],
   [ok x.farmNurseryLoggingBuilding],
   [ok (x.farmNurseryLoggingBuilding && x.largestTank ≤ 20000)],
   [ok (x.farmNurseryLoggingBuilding && x.usableStorage ≤ 75000)],
   [ok x.smallDock]]

def resourceFees46012Rows (x : MineralAndOilData) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true 109750000],
   [val true 54875000],
   [val true 54875000]]

def resourceFees46024Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.renewable],
   [ok v.production],
   [ok v.receiving]]

def resourceFees46054Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok v.notifyStop, day v.changeEffective],
   [ok x.sectionKPurposes],
   [ok x.securityDraw],
   [ok x.borrowing],
   [ok v.mayResume],
   [ok (ResourceFee.mayResume x.cash false)],
   [ok x.sectionKPurposes],
   [ok (x.securityDraw || x.borrowing)],
   [day (v.changeEffective.filter (fun _ => x.directedResume && v.mayResume))]]

def resourceFees46101Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.registerResponsePrevention.1],
   [ok v.registerResponsePrevention.2]]

def resourceFees46151Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.feeReturn],
   [fractionProjection v.oil (fun z => (z.caPreventionUnits+z.caResponseUnits,42000)), ok x.authenticatedElectronic],
   [day v.oilAnnual]]

def resourceFees46653Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[ok v.requiredRefund],
   [ok (x.cash > 54875000)],
   [ok (!(x.refundBlockingKPurposes || x.securityDraw || x.borrowing))],
   [val v.refundAllocation.isSome (x.cash-54875000)],
   [ok (10*x.cash ≤ 11*54875000)],
   [ok x.dueThisYear]]

def resourceFees47000Rows (x : MineralAndOilData) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[traceIf x.harvest.isSome "Lithium Extraction Tax Law"],
   [traceIf x.harvest.isSome "In-state industry and communities"],
   [ok (x.localExtractionStorage && !x.salesUseTax)],
   [traceIf x.harvest.isSome "Statewide concern"]]

def resourceFees47002Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.lithium.isSome],
   [traceIf x.harvest.isSome "California Department of Tax and Fee Administration"],
   [ok (x.harvest.any (fun z => z.producerNaturalExtractionHere))],
   [ok x.geothermal],
   [ok x.geothermalDefined],
   [ok (x.harvest.any (fun z => z.producerNaturalExtractionHere))],
   [fractionProjection v.lithium (fun z => (z.thisQuarterGrams,1000000))],
   [ok x.mineralDefined],
   [ok (x.harvest.any (fun z => z.producerNaturalExtractionHere))],
   [traceIf x.harvest.isSome "Citizens Oversight Committee"]]

def resourceFees47010Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[fractionProjection v.lithium (fun z => (z.microDollars,1000000))],
   [num (v.lithium.map (fun z => z.nextQuarterGrams))],
   [num (v.lithium.map (fun z => z.openingGrams))],
   [traceIf v.lithium.isSome "2025 indexed dollars per tonne 413, 620, 826"],
   [day (v.lithium.map (fun z => z.nominalDeadline))]]

def resourceFees47020Rows (x : MineralAndOilData) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.localExtractionStorage],
   [ok (x.localExtractionStorage && !x.salesUseTax)],
   [ok x.salesUseTax]]

def resourceFees47070Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day (v.lithium.map (fun z => z.nominalDeadline))],
   [ok (v.lithium.isSome && x.authenticatedElectronic)]]

def resourceFees47080Rows (x : MineralAndOilData) : TradeRows :=


  [[traceIf x.harvest.isSome "Collections, reports, refunds and appeals"],
   [traceIf x.harvest.isSome "Emergency rule subject to Government Code Chapter 3.5"]]

def resourceFees47090Rows (x : MineralAndOilData) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok x.permitRegistered],
   [day (x.harvest.map (fun t => ⟨t.day.year,9,1⟩))]]

def resourceFees47100Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let community (i : Nat) := ok (x.imperial && lithiumCommunities[i]? == some x.community)
  let value (p : Option (Nat × Nat)) := fractionProjection p (fun (a,b) => (Int.ofNat a,b))

  [[val true v.netMineralReceipts],
   [value v.countyShare, ok x.separateCountyAccount],
   [value v.minimumAffected, ok (v.meetsMinimum == some true), ok (x.imperial && x.additionallyAffected)],
   [ok v.directImpact],
   [community 0],
   [community 1],
   [community 2],
   [community 3],
   [community 4],
   [ok v.indirectImpact],
   [community 5],
   [community 6],
   [community 7],
   [community 8],
   [community 9],
   [community 10],
   [community 11],
   [community 12],
   [community 13],
   [community 14],
   [community 15],
   [community 16],
   [community 17],
   [community 18],
   [ok (x.imperial && x.annualCommunityReport)],
   [ratioIf true v.netMineralReceipts 5],
   [value (v.specialShare.filter fun _ => x.imperial)],
   [value (v.specialShare.filter fun _ => !x.imperial)]]

def resourceFees47115Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[traceIf v.reportDue.isSome "Prior-year distribution, allocations and recommendations"],
   [day v.reportDue],
   [ok (v.reportDue.isSome && x.report9795)]]

def resourceFees50108Rows (x : MineralAndOilData) : TradeRows :=
  let v := collectMineralFees x
  let ok (b : Bool) := traceIf b "Applicable"

  [[centProjection v.maintenance (fun z => z.cents)],
   [ok v.continuingRights]]

def resourceFees46001_5Rows (x : MineralAndOilData) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let act := x.notification.isSome

  [[traceIf act "Department regulation authority"],
   [ok x.emergency861or148]]

def mineralRemittancesCalcRule (k : String) (x : MineralAndOilData) : Option (Resolution MineralAndOilTax) := do
  guard (["CA:46011@RTC46011.202111586","CA:46012@RTC46012.199636214","CA:46024@RTC46024.202111590","CA:46054@RTC46054.200737319","CA:46101@RTC46101.202111594","CA:46151@RTC46151.202111595","CA:46653@RTC46653.200737320","CA:47000@RTC47000.2022636","CA:47002@RTC47002.20235062","CA:47010@RTC47010.2022636","CA:47020@RTC47020.2022636","CA:47070@RTC47070.2022636","CA:47080@RTC47080.2022636","CA:47090@RTC47090.2022636","CA:47100@RTC47100.20245961","CA:47115@RTC47115.20235063","CA:50108@RTC50108.20247264","CA:46001.5@RTC46001.5.202111583"].contains k)
  let r ← applyCollectMineralFees x
  return .onlyWhen true r r

theorem mineralRemittancesCalc_exact (k : String) (x : MineralAndOilData) (r : MineralAndOilTax) :
    resolve (mineralRemittancesCalcRule k) x = some r ↔ permits (mineralRemittancesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MineralRemittancesQuestion where
  | resourceFees46011 (facts : MineralAndOilData)
  | resourceFees46012 (facts : MineralAndOilData)
  | resourceFees46024 (facts : MineralAndOilData)
  | resourceFees46054 (facts : MineralAndOilData)
  | resourceFees46101 (facts : MineralAndOilData)
  | resourceFees46151 (facts : MineralAndOilData)
  | resourceFees46653 (facts : MineralAndOilData)
  | resourceFees47000 (facts : MineralAndOilData)
  | resourceFees47002 (facts : MineralAndOilData)
  | resourceFees47010 (facts : MineralAndOilData)
  | resourceFees47020 (facts : MineralAndOilData)
  | resourceFees47070 (facts : MineralAndOilData)
  | resourceFees47080 (facts : MineralAndOilData)
  | resourceFees47090 (facts : MineralAndOilData)
  | resourceFees47100 (facts : MineralAndOilData)
  | resourceFees47115 (facts : MineralAndOilData)
  | resourceFees50108 (facts : MineralAndOilData)
  | resourceFees46001_5 (facts : MineralAndOilData)
  deriving Repr, ToJson, FromJson

def mineralRemittancesPlan : MineralRemittancesQuestion → Plan TradeEffect
  | .resourceFees46011 x => ⟨"CA:46011@RTC46011.202111586",resourceFees46011Rows x⟩
  | .resourceFees46012 x => ⟨"CA:46012@RTC46012.199636214",resourceFees46012Rows x⟩
  | .resourceFees46024 x => ⟨"CA:46024@RTC46024.202111590",resourceFees46024Rows x⟩
  | .resourceFees46054 x => ⟨"CA:46054@RTC46054.200737319",resourceFees46054Rows x⟩
  | .resourceFees46101 x => ⟨"CA:46101@RTC46101.202111594",resourceFees46101Rows x⟩
  | .resourceFees46151 x => ⟨"CA:46151@RTC46151.202111595",resourceFees46151Rows x⟩
  | .resourceFees46653 x => ⟨"CA:46653@RTC46653.200737320",resourceFees46653Rows x⟩
  | .resourceFees47000 x => ⟨"CA:47000@RTC47000.2022636",resourceFees47000Rows x⟩
  | .resourceFees47002 x => ⟨"CA:47002@RTC47002.20235062",resourceFees47002Rows x⟩
  | .resourceFees47010 x => ⟨"CA:47010@RTC47010.2022636",resourceFees47010Rows x⟩
  | .resourceFees47020 x => ⟨"CA:47020@RTC47020.2022636",resourceFees47020Rows x⟩
  | .resourceFees47070 x => ⟨"CA:47070@RTC47070.2022636",resourceFees47070Rows x⟩
  | .resourceFees47080 x => ⟨"CA:47080@RTC47080.2022636",resourceFees47080Rows x⟩
  | .resourceFees47090 x => ⟨"CA:47090@RTC47090.2022636",resourceFees47090Rows x⟩
  | .resourceFees47100 x => ⟨"CA:47100@RTC47100.20245961",resourceFees47100Rows x⟩
  | .resourceFees47115 x => ⟨"CA:47115@RTC47115.20235063",resourceFees47115Rows x⟩
  | .resourceFees50108 x => ⟨"CA:50108@RTC50108.20247264",resourceFees50108Rows x⟩
  | .resourceFees46001_5 x => ⟨"CA:46001.5@RTC46001.5.202111583",resourceFees46001_5Rows x⟩

abbrev mineralRemittancesRule := readPlan mineralRemittancesPlan
theorem mineralRemittances_cases (k : String) (x : MineralRemittancesQuestion) (v : Judgments TradeEffect) :
    resolve (mineralRemittancesRule k) x = some v ↔ permits (mineralRemittancesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
