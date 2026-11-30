import TaxLaw.MarketEntries
import TaxLaw.ElectionContinuityForS
import TaxLaw.AllocationOfDepletion
import TaxLaw.MineInterests
import TaxLaw.AssessmentPeriod

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

namespace MiningEncoding
deriving instance Repr, ToJson, FromJson for Extraction.MineExpense, Extraction.Held
end MiningEncoding
inductive MineStage where
  | coal | sulfur | iron | ore | powderedStone | carbonates | clay | shale | otherAuthorized | ineligible
  deriving Repr, DecidableEq, ToJson, FromJson

inductive DepletionSale where
  | retail | brand | operated | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive AttributionOfWell where
  | none | family | controlled | common | partnership | sEntity
  deriving Repr, DecidableEq, ToJson, FromJson
structure ExtractionReceipts where
  treatmentReceipts : Nat
  transportReceipts : Nat
  distance : Nat
  excludedLeaseBonus : Nat
  ownerTreatment : Bool
  extraDistancePermitted : Bool
  oldWasteOwner : Bool
  geothermalDomestic : Bool
  brineLakeNotSalt : Bool
  process : MineStage
  deriving Repr, ToJson, FromJson

structure WellQuantities where
  oilBarrels : Nat
  gasFeet : Nat
  producingWells : Nat
  gravityTenths60F : Nat
  gasElectionDaily : Nat
  ordinaryMarginalOffsetDaily : Nat
  groupedShareBp : Nat
  relatedShareBp : Nat
  heavySubstantiallyAll : Bool
  electOrdinaryAllocation : Bool
  fixedContract1975NoAdjustment : Bool
  partialInterest : Bool
  nonCalendar : Bool
  brineWellBegun : Option California.Date
  retail : DepletionSale
  attribution : AttributionOfWell
  deriving Repr, ToJson, FromJson

structure MineOutlays where
  expense : Extraction.MineExpense
  paidYear : Nat
  eligibleMonthsCurrent : Nat
  soldRemainingUnits : Nat
  remainingUnits : Nat
  beforeYearBalance : Nat
  productionReceipts : Nat
  stillInDevelopment : Bool
  allPriorAndFuture : Bool
  election : Option California.Date
  refundLimit : Option California.Date
  deriving Repr, ToJson, FromJson

structure MineRecovery where
  event : Extraction.Recovery
  priorAndCurrentChargeable : Nat
  priorDepletionDifference : Nat
  earlierRecognized : Nat
  excludedSpending : Nat
  undividedBp : Nat
  basis : Nat
  amountOrFMV : Nat
  portion : Bool
  eligibleExceptionsConfirmed : Bool
  coal631 : Bool
  designatedMine : Bool
  partner : Bool
  interestInherited : Bool
  deriving Repr, ToJson, FromJson
structure MineralExpenseClaim where
  deductedSixtieths : Nat
  costOnly : Nat
  deferredRemaining : Nat
  newDeferred : Nat
  assessmentAtLeast : Option California.Date
  deriving Repr, DecidableEq, ToJson, FromJson

def deductibleProject (q : MineOutlays) : Option MineralExpenseClaim := do
  let e := q.expense
  let elected := e.electedExploration && q.allPriorAndFuture &&
    q.election.all (fun d => d.valid && q.refundLimit.any (fun a => a.valid && d.stamp ≤ a.stamp))
  let whenPaid := q.paidYear == 2025
  let cost := e.amountEligible
  let limit := q.election.map (fun d => Procedure.months d 24)
  guard (q.paidYear ≤ 2025 && q.eligibleMonthsCurrent ≤ 12)
  match Extraction.expense { e with electedExploration := elected } with
  | .outside => none
  | .overTen => some ⟨if 2025 < q.paidYear+10 then 6*cost else 0,0,0,0,limit⟩
  | .foreignCost => some ⟨0,if whenPaid then cost else 0,0,0,limit⟩
  | .onUnitSale =>
    let now := if whenPaid then cost else 0
    let deferred := if q.stillInDevelopment then now-q.productionReceipts else now
    let aggregate := deferred+q.beforeYearBalance
    if q.soldRemainingUnits > q.remainingUnits then none else
    let portion := if q.remainingUnits == 0 then 0 else DRD.ratio q.soldRemainingUnits q.remainingUnits aggregate
    some ⟨60*(now-deferred+portion),0,aggregate-portion,deferred,limit⟩
  | .expenseAndOver60Months instant scheduled =>
    let months := if 2025 ≤ q.paidYear+5 then q.eligibleMonthsCurrent else 0
    some ⟨(if whenPaid then 60*instant else 0)+months*scheduled,0,0,0,limit⟩

def depletionStage : Extraction.Recovery → Nat
  | .produces true => 1
  | .produces false => 2
  | .royalty => 3
  | .disposed .. => 4

def recoupMine (q : MineRecovery) (otherwise : Nat) : Option Extraction.RecoveryResult := do
  guard (q.undividedBp ≤ 10000 && q.designatedMine && q.eligibleExceptionsConfirmed)
  let previous := q.priorAndCurrentChargeable-q.priorDepletionDifference-q.earlierRecognized
  let disposed := depletionStage q.event == 4
  let balance := if disposed then DRD.ratio q.undividedBp 10000 (previous-q.excludedSpending) else previous
  let event := match q.event with
    | .disposed limit delegated => Extraction.Recovery.disposed
        (if q.coal631 then limit else min limit (q.amountOrFMV-q.basis)) delegated
    | c => c
  let r := Extraction.recover ⟨event,balance,otherwise,true⟩
  if disposed then return { r with unrecovered := previous-r.income }
  return r

def stripperProduction (q : WellQuantities) :=
  q.producingWells > 0 && 6000*q.oilBarrels+q.gasFeet ≤ 6000*15*365*q.producingWells

def heavyProduction (q : WellQuantities) := q.heavySubstantiallyAll && q.gravityTenths60F ≤ 200

def extractQuota (q : WellQuantities) :=
  let priority := if q.electOrdinaryAllocation || stripperProduction q || heavyProduction q then 0
    else q.ordinaryMarginalOffsetDaily
  Extraction.basicQuota q.gasElectionDaily priority

def quantityForTax (m : Extraction.Mineral) (q : WellQuantities) (f : Extraction.Fuel) :=
  let ceilings := extractQuota q
  let daily := if m == .naturalGas then ceilings.2 else ceilings.1
  let quota := daily*365*min q.groupedShareBp 10000/10000
  { f with
    regulatedOrFixedContractGas := f.regulatedOrFixedContractGas && q.fixedContract1975NoAdjustment
    geopressuredBrine := f.geopressuredBrine &&
      q.brineWellBegun.any (fun (d : California.Date) => d.valid && 19780930 < d.stamp && d.stamp < 19840101)
    unitsUnderAllocatedQuota := min f.unitsUnderAllocatedQuota quota }

def miningAdditional (x : ExtractionReceipts) :=
  if !x.ownerTreatment || x.process == .ineligible then 0 else
    x.treatmentReceipts + (if x.extraDistancePermitted || x.distance ≤ 50 then x.transportReceipts else 0)

def partyNo : Extraction.Held → Nat
  | .single => 0
  | .lease _ => 1
  | .life => 2
  | .trust .. => 3
  | .estate _ => 4

structure MineAccount where
  deposit : Extraction.Deposit
  holder : Extraction.Held
  revised : Option MinimumLaw.Units := none
  extraction : Option ExtractionReceipts := none
  quantities : Option WellQuantities := none
  outlay : Option MineOutlays := none
  recovery : Option MineRecovery := none
  company : Option Extraction.Mine := none
  deriving Repr, FromJson, ToJson

structure OwnerDepletion where
  grossForDepletion : Nat
  quota : Option (Nat × Nat)
  cappedUnits : Option Nat
  us : Option Extraction.Depleted
  ca : Option Extraction.Depleted
  recovered : Option Extraction.RecoveryResult
  allowedUS : Option Nat
  allocated : Option (Nat × Nat)
  expense : Option MineralExpenseClaim
  companyTaxes : Option (Int × Int)
  deriving Repr, DecidableEq, ToJson

def resourceReturn (x : MineAccount) : OwnerDepletion :=
  let a := x.deposit
  let hot := x.extraction.any ExtractionReceipts.geothermalDomestic
  let fuel := a.fuel?.map (fun f => (x.quantities.map (fun q => quantityForTax a.mineral q f)).getD f)
  let initial := if hot then { a with mineral := .domesticMetal2 } else { a with fuel? := fuel }
  let exclude := hot || (Extraction.well a.mineral && Extraction.rate false initial == 1500)
  let bonus := if exclude then (x.extraction.map ExtractionReceipts.excludedLeaseBonus).getD 0 else 0
  let gross := a.grossExtraction+(x.extraction.map miningAdditional).getD 0-bonus
  let revised := x.revised.map (fun u =>
    { initial with
      adjustedMineralBasis := MinimumLaw.basis611 u, costUnitsTaken := u.takenThisYear,
      recoverableIncludingTaken := MinimumLaw.revisedQuantity u })
  let asset := { revised.getD initial with grossExtraction := gross }
  let valid := Extraction.verified asset && Extraction.firstShare x.holder ≤ 10000 &&
    x.quantities.all (fun z => !z.nonCalendar && z.groupedShareBp ≤ 10000)
  let us := if valid then some (Extraction.allowance false asset) else none
  let state := if valid then some (Extraction.allowance true asset) else none
  let recaptured := x.recovery.bind (fun r => us.bind (fun q => recoupMine r q.allowance))
  let remaining := if x.recovery.any (fun r => depletionStage r.event != 4)
    then recaptured.map Extraction.RecoveryResult.allowedDepletion else us.map Extraction.Depleted.allowance
  { grossForDepletion := gross
    quota := x.quantities.map extractQuota
    cappedUnits := fuel.map Extraction.Fuel.unitsUnderAllocatedQuota
    us := us
    ca := state
    recovered := recaptured
    allowedUS := remaining
    allocated := remaining.map (fun n => Extraction.allocate n x.holder)
    expense := x.outlay.bind deductibleProject
    companyTaxes := x.company.bind (fun b => (Extraction.oreSale { b with deposit := asset }).toOption.map (fun r => (r.corporation.federal.netTax,r.corporation.california.tax))) }

def applyResourceReturn (x : MineAccount) := some (resourceReturn x)

def mineOutlay : MineAccount :=
  let development : Extraction.MineExpense := ⟨true,true,false,true,false,false,false,true,false,true,false,false,40000⟩
  { deposit := MinimumLaw.mineOwner false, holder := .trust (some 2500) 5000,
    outlay := some ⟨development,2025,0,1,10,0,10000,true,false,none,none⟩,
    recovery := some ⟨.produces false,30000,5000,0,0,10000,0,0,false,true,false,true,false,false⟩ }

def ordinaryWell : MineAccount := { deposit := MinimumLaw.wellOwner 5000000, holder := .single }

theorem developmental_receipts_limit_deferral :
    ((resourceReturn mineOutlay).expense.map MineralExpenseClaim.deferredRemaining) = some 27000 :=
  by decide +kernel

theorem well_retail_threshold_and_cost_floor :
    ((resourceReturn ordinaryWell).us.map Extraction.Depleted.usedBP) = some 1500 ∧
    ((resourceReturn { ordinaryWell with deposit := MinimumLaw.wellOwner 5000001 }).us.map
      Extraction.Depleted.allowance) = some 80000 := by decide +kernel

def ownResourcesRows (x : MineAccount) : TradeRows :=
  let v := resourceReturn x
  let allocated (n : Nat) := cashProjection (v.allocated.filter (fun _ => partyNo x.holder == n)) (fun q => q.1)

  [[cashProjection v.allowedUS (fun z => z)],
   [allocated 1],
   [allocated 2],
   [allocated 3],
   [allocated 4],
   [traceIf true "Improvement depreciation under section 167"]]

def mineralRateRows (x : MineAccount) : TradeRows :=
  let v := resourceReturn x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let m := x.deposit.mineral
  let bp := (v.us.map Extraction.Depleted.usedBP).getD 0
  let well := Extraction.well m
  let geothermal := x.extraction.any ExtractionReceipts.geothermalDomestic
  let rate (b : Bool) := countIf (b && !geothermal) bp
  let stage (k : MineStage) := cashProjection (x.extraction.filter (fun z => z.process == k)) (fun z => miningAdditional z)

  List.flatten
    [[[cashProjection v.us (fun z => z.allowance)],
      [num (v.us.map (fun z => z.usedBP))],
      [rate (m == .critical1)],
      [rate (m == .critical1)],
      [rate (m == .domesticMetal2 || m == .ironUS)],
      [rate (m == .domesticMetal2 || m == .ironUS)],
      [rate (m == .oilShale)],
      [rate (m == .ores3)],
      [rate (m == .ores3)],
      [rate (m == .listed4 || m == .coal)],
      [rate (m == .brick5)]],
     List.replicate 3 [rate (m == .aggregate6)],
     [[rate (Extraction.basicRate m > 0)],
      [rate (m == .noPercentage)],
      [rate (m == .noPercentage)],
      [ok well],
      [ok (x.extraction.any (fun z => z.brineLakeNotSalt))],
      [val true v.grossForDepletion],
      [val true v.grossForDepletion],
      [ok (x.extraction.any (fun z => z.distance ≤ 50 || z.extraDistancePermitted))],
      [ok (x.extraction.any (fun z => z.oldWasteOwner))],
      [ok (x.extraction.any (fun z => z.ownerTreatment))],
      [stage .coal],
      [stage .sulfur],
      [stage .iron],
      [stage .ore],
      [stage .powderedStone],
      [stage .carbonates],
      [stage .clay],
      [stage .shale],
      [stage .otherAuthorized],
      [stage .ineligible],
      [ok well],
      [ok geothermal],
      [ok geothermal],
      [countIf geothermal 1500],
      [ok geothermal],
      [val geothermal v.grossForDepletion]]]

def mineDevelopmentRows (x : MineAccount) : TradeRows :=
  let v := resourceReturn x
  let ok (b : Bool) := traceIf b "Applicable"
  let develop := x.outlay.any (fun z => z.expense.development)
  let abroad := x.outlay.any (fun z => z.expense.foreign)
  let amortize := x.outlay.any (fun z => z.expense.elect59e)
  let expense (b : Bool) := fractionProjection (v.expense.filter (fun _ => b)) (fun q => ((q.deductedSixtieths : Int),60))

  List.flatten
    [[[expense develop],
      [expense develop],
      [cashProjection v.expense (fun z => z.deferredRemaining)]],
     List.replicate 3 [ok (abroad && develop)],
     [[cashProjection v.expense (fun z => z.costOnly)],
      [expense (abroad && develop)],
      [expense (develop && amortize)]]]

def priorExplorationRows (x : MineAccount) : TradeRows :=
  let v := resourceReturn x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let which := (x.recovery.map (fun z => depletionStage z.event)).getD 0
  let develop := x.outlay.any (fun z => z.expense.development)
  let explore := x.outlay.isSome && !develop
  let abroad := x.outlay.any (fun z => z.expense.foreign)
  let amortize := x.outlay.any (fun z => z.expense.elect59e)
  let expense (b : Bool) := fractionProjection (v.expense.filter (fun _ => b)) (fun q => ((q.deductedSixtieths : Int),60))

  List.flatten
    [[[expense explore],
      [expense explore],
      [ok (x.outlay.any (fun z => z.expense.electedExploration && z.allPriorAndFuture))],
      [day (v.expense.bind MineralExpenseClaim.assessmentAtLeast)],
      [ok (which == 1 || which == 2)],
      [cashProjection v.recovered (fun z => z.basisAdded)],
      [cashProjection v.recovered (fun z => z.depletionBlockedNoBasisReduction)],
      [ok (which == 1)],
      [ok (which == 1)],
      [ok (which == 3)],
      [cashProjection (v.recovered.filter (fun _ => which == 4)) (fun z => z.income)],
      [cashProjection v.recovered (fun z => z.unrecovered)],
      [cashProjection x.recovery (fun z => (z.amountOrFMV-z.basis : Nat))],
      [cashProjection x.recovery (fun z => z.amountOrFMV)],
      [cashProjection x.recovery (fun z => z.basis)],
      [cashProjection (v.recovered.filter (fun _ => which == 4)) (fun z => z.income)],
      [ok (x.recovery.any (fun z => z.portion))],
      [ok (x.recovery.any (fun z => z.portion))],
      [num (x.recovery.map (fun z => z.undividedBp))],
      [cashProjection x.recovery (fun z => z.excludedSpending)],
      [ok (x.recovery.any (fun z => z.eligibleExceptionsConfirmed))],
      [ok (x.recovery.any (fun z => z.eligibleExceptionsConfirmed))],
      [ok (v.recovered.any (fun z => z.need1254))],
      [cashProjection v.recovered (fun z => z.allowedDepletion)],
      [checkIf x.recovery.isSome "Review regulatory basis adjustments"],
      [cashProjection v.recovered (fun z => z.unrecovered)],
      [cashProjection v.recovered (fun z => z.unrecovered)],
      [cashProjection x.recovery (fun z => z.priorAndCurrentChargeable)],
      [cashProjection x.recovery (fun z => z.priorDepletionDifference)],
      [cashProjection x.recovery (fun z => z.earlierRecognized)],
      [ok (x.recovery.any (fun z => z.designatedMine))],
      [ok (x.recovery.any (fun z => z.coal631))],
      [ok (x.recovery.any (fun z => z.interestInherited))],
      [ok (x.recovery.any (fun z => z.partner))]],
     List.replicate 3 [ok (abroad && explore)],
     [[cashProjection v.expense (fun z => z.costOnly)],
      [expense (abroad && explore)],
      [expense (explore && amortize)]]]

def wellLimitRows (x : MineAccount) : TradeRows :=
  let v := resourceReturn x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let m := x.deposit.mineral
  let fuel := x.deposit.fuel?.map (fun f => { f with unitsUnderAllocatedQuota := v.cappedUnits.getD 0 })
  let bp := (v.us.map Extraction.Depleted.usedBP).getD 0
  let well := Extraction.well m
  let gas := m == .naturalGas
  let legacy := gas && bp == 2200
  let independent := well && bp == 1500
  let marginal := independent && x.quantities.any (fun q => stripperProduction q || heavyProduction q)
  let via (k : AttributionOfWell) := num ((x.quantities.filter (fun z => z.attribution == k)).map WellQuantities.groupedShareBp)

  List.flatten
    [[[cashProjection v.us (fun z => z.costDepletion)],
      [countIf legacy 2200],
      [traceIf gas "Regulated gas sold before July 1976 only"],
      [ok (x.quantities.any (fun z => z.fixedContract1975NoAdjustment))],
      [countIf legacy 2200],
      [countIf (gas && bp == 1000) 1000],
      [ok gas],
      [ok (x.quantities.any (fun z => z.fixedContract1975NoAdjustment))],
      [traceIf gas "Regulated gas sold before July 1976 only"],
      [countIf (gas && bp == 1000) 1000],
      [countIf (gas && bp == 1000) 1000],
      [day (x.quantities.bind WellQuantities.brineWellBegun)],
      [countIf independent bp],
      [num (v.quota.map (fun z => z.1))],
      [num (v.quota.map (fun z => z.2))],
      [countIf independent bp],
      [countIf independent bp],
      [num (v.quota.map (fun z => z.1))],
      [ok (x.quantities.any (fun z => z.partialInterest))],
      [num (v.quota.map (fun z => z.1))],
      [num (v.quota.map (fun z => z.1))],
      [num (x.quantities.map (fun z => z.ordinaryMarginalOffsetDaily))],
      [countIf well 1000],
      [num (v.quota.map (fun z => z.2))],
      [traceIf true "Former paragraph (5) repealed"],
      [countIf marginal 15],
      [num (x.quantities.map (fun z => z.oilBarrels))],
      [num (x.quantities.map (fun z => z.gasFeet))],
      [countIf marginal 15],
      [ok (x.quantities.any (fun z => z.electOrdinaryAllocation))],
      [countIf marginal 15],
      [countIf marginal 15],
      [countIf marginal 0],
      [countIf marginal 15],
      [ok marginal],
      [ok (x.quantities.any (fun z => stripperProduction z))],
      [ok (x.quantities.any (fun z => heavyProduction z))],
      [ok (x.quantities.any (fun z => stripperProduction z))],
      [fractionProjection x.quantities (fun z => (((6000*z.oilBarrels+z.gasFeet : Nat) : Int),365*6000))],
      [num (x.quantities.map (fun z => z.producingWells))],
      [ok (x.quantities.any (fun z => stripperProduction z))],
      [ok (x.quantities.any (fun z => heavyProduction z))],
      [ok well],
      [num (x.quantities.map (fun z => z.oilBarrels))],
      [ok (x.quantities.any (fun z => z.partialInterest))],
      [fractionProjection fuel (fun z => ((z.unitsUnderAllocatedQuota : Int),z.aggregateUnitsUsed))],
      [fractionProjection fuel (fun z => ((z.unitsUnderAllocatedQuota : Int),z.aggregateUnitsUsed))],
      [ok (x.quantities.any (fun z => z.oilBarrels > 0 && z.gasFeet > 0))],
      [via .partnership],
      [via .controlled],
      [via .common],
      [via .family],
      [num (x.quantities.map (fun z => z.groupedShareBp))],
      [via .controlled],
      [num (x.quantities.map (fun z => z.groupedShareBp))],
      [via .family],
      [countIf gas 6000],
      [ok (x.quantities.any (fun z => z.nonCalendar))],
      [ok (legacy || (gas && bp == 1000))],
      [via .sEntity],
      [via .sEntity],
      [ratioIf independent (65*((fuel.map Extraction.Fuel.annualAdjustedTaxableIncome).getD 0 : Nat)) 100]],
     List.replicate 5 [cashProjection fuel (fun z => z.annualAdjustedTaxableIncome)],
     [[cashProjection v.us (fun z => z.excess65ToCarry)],
      [cashProjection fuel (fun z => z.specifiedRetailReceipts)],
      [ok (x.quantities.any (fun z => z.retail == .retail))],
      [ok (x.quantities.any (fun z => z.retail == .brand || z.retail == .operated))],
      [ok (x.quantities.any (fun z => z.retail == .brand))],
      [ok (x.quantities.any (fun z => z.retail == .operated))],
      [ok (fuel.any (fun z => z.specifiedRetailReceipts ≤ 5000000))]],
     List.replicate 5 [ok (x.quantities.any (fun z => z.relatedShareBp ≥ 500))],
     [[ok (fuel.any (fun z => z.groupedRefineryBarrels > 75000*z.daysInYear))],
      [val independent v.grossForDepletion],
      [ok well],
      [ok (m == .petroleum)],
      [ok gas],
      [ok (fuel.any Extraction.Fuel.domestic)],
      [countIf well 42]]]

def extractionByOwnerCalcRule (k : String) (x : MineAccount) : Option (Resolution OwnerDepletion) := do
  guard (["US:611","US:613","US:616","US:617","US:613A"].contains k)
  let r ← applyResourceReturn x
  return .onlyWhen true r r

theorem extractionByOwnerCalc_exact (k : String) (x : MineAccount) (r : OwnerDepletion) :
    resolve (extractionByOwnerCalcRule k) x = some r ↔ permits (extractionByOwnerCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ExtractionByOwnerQuestion where
  | ownResources (facts : MineAccount)
  | mineralRate (facts : MineAccount)
  | mineDevelopment (facts : MineAccount)
  | priorExploration (facts : MineAccount)
  | wellLimit (facts : MineAccount)
  deriving Repr, ToJson, FromJson

def extractionByOwnerPlan : ExtractionByOwnerQuestion → Plan TradeEffect
  | .ownResources x => ⟨"US:611",ownResourcesRows x⟩
  | .mineralRate x => ⟨"US:613",mineralRateRows x⟩
  | .mineDevelopment x => ⟨"US:616",mineDevelopmentRows x⟩
  | .priorExploration x => ⟨"US:617",priorExplorationRows x⟩
  | .wellLimit x => ⟨"US:613A",wellLimitRows x⟩

abbrev extractionByOwnerRule := readPlan extractionByOwnerPlan
theorem extractionByOwner_cases (k : String) (x : ExtractionByOwnerQuestion) (v : Judgments TradeEffect) :
    resolve (extractionByOwnerRule k) x = some v ↔ permits (extractionByOwnerRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
