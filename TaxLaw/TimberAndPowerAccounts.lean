import TaxLaw.MarketEntries
import TaxLaw.TimberYield
import TaxLaw.ElectricUse
import TaxLaw.EnergyAccounts
import TaxLaw.ForestProceeds
import TaxLaw.PurchaserExposure
import TaxLaw.QuarterReceipts
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
/-- Keep both certified ratios exact for the transitional 50/50 year. -/
def countyYieldShare (y balance county : Nat) (origin guarantees : List Nat) : Option (Nat × Nat) := do
  let (fromTimber,total) ← Utilities.apportion balance origin
  let numerator ← fromTimber[county]?
  if y ≥ 1984 then return (numerator,total)
  if y != 1983 || origin.length != guarantees.length then none else
    let (guaranteed,allCounties) ← Utilities.apportion balance guarantees
    let floorAmount ← guaranteed[county]?
    return (numerator*allCounties + floorAmount*total,2*total*allCounties)

structure TimberPowerData where
  minimumQuoteLot : Nat := 0
  priorRate : Nat := 0
  priorGeneral : Nat := 0
  priorAssessed : Nat := 0
  generalTaxes : Nat := 0
  generalAssessed : Nat := 0
  adjustmentYear : Nat := 0
  fundFiscalStart : Nat := 0
  collected : Nat := 0
  tax38301 : Nat := 0
  boardCosts : Nat := 0
  foresterCosts : Nat := 0
  refunds : Nat := 0
  county : Nat := 0
  countyReceivedDollars : Nat := 0
  gaapWrittenOff : Nat := 0
  previouslyPaid : Nat := 0
  subsequentlyRecovered : Nat := 0
  energyFund : Nat := 0
  energyRefunds : Nat := 0
  novemberMicrodollars : Nat := 0
  nationalForest : Bool := false
  federalBill : Bool := false
  approvedAlternative : Bool := false
  hearing : Bool := false
  christmasTrees : Bool := false
  nearestMarketPrice : Bool := false
  conversionValidated : Bool := false
  approvedDamageAdjustment : Bool := false
  uniformlyTaxedExcluded : Bool := false
  landOnlyExcluded : Bool := false
  exemptionsAdjusted : Bool := false
  closed : Bool := false
  controlledWhenDue : Bool := false
  intentional : Bool := false
  conscious : Bool := false
  voluntary : Bool := false
  november : Bool := false
  forSale : Bool := false
  ownOrTenantOnly : Bool := false
  boardReclassifiesPurchaser : Bool := false
  buyerUnpaid : Bool := false
  authorizedAuthenticated : Bool := false
  chargedOffGAAP : Bool := false
  ongoingEnergyPurpose : Bool := false
  budgetAct : Bool := false
  independentReviewer : Bool := false
  convenientBoardOffice : Bool := false
  reasonableTime : Bool := false
  recorded : Bool := false
  advanceNotice : Bool := false
  rightToCopy : Bool := false
  advisedOfAgent : Bool := false
  firstDelivery : Option California.Date := none
  deposited : Option California.Date := none
  countyReceived : Option California.Date := none
  fixedMicrodollars : Option Nat := none
  certifiedOrigins : List Nat := []
  countyGuarantees : List Nat := []
  districtGuarantees : List Nat := []
  trees : Option Utilities.Quarter := none
  supply : Option Utilities.Electric := none
  officer : Option ExciseSecurity.Amounts := none
  deriving Repr, FromJson, ToJson

structure TimberPowerStatement where
  localScale : Bool
  timber : Option Utilities.Yield
  proposedPerThousand : Option Nat
  officerCents : Option Nat
  timberDeposit : Option Nat
  distributable : Option Nat
  countyFraction : Option (Nat × Nat)
  stateDistribution : Option California.Date
  countyDistribution : Option California.Date
  districtFractions : Option (List Nat × Nat)
  utility : Bool
  power : Option Utilities.Current
  rateAnnual : Option Nat
  waiverDeductionRecovery : Option (Nat × Nat × Nat)
  energyFiling : Option California.Date
  programBudget : Nat
  conferenceCompliance : Bool
  deriving Repr, DecidableEq, ToJson

def fileTimberPower (x : TimberPowerData) : TimberPowerStatement :=
  let localScale := x.trees.any fun t =>
    if x.nationalForest then x.federalBill || (x.approvedAlternative && x.hearing)
    else x.approvedAlternative || x.firstDelivery.any
      (fun d => d.valid && t.scaleDate.stamp ≤ d.stamp)
  let validatedTree := localScale && x.conversionValidated &&
    (!x.christmasTrees || (x.nearestMarketPrice && x.minimumQuoteLot ≥ 100))
  let timberBill := (x.trees.filter fun _ => validatedTree).bind (fun t => (Utilities.yieldReport t).toOption)
  let rate := if x.adjustmentYear ≥ 1978 && x.uniformlyTaxedExcluded && x.landOnlyExcluded && x.exemptionsAdjusted then
    Utilities.adjustedPerThousand x.priorRate x.priorGeneral
      ((if x.adjustmentYear == 1981 then 4 else 1)*x.priorAssessed) x.generalTaxes x.generalAssessed
    else none
  let fund := x.deposited.filter (·.valid) |>.map fun d =>
    if d.stamp ≥ 19830801 then x.collected else x.collected-x.tax38301
  let balance := fund.map fun n => n-x.boardCosts-x.foresterCosts-x.refunds
  let y := x.fundFiscalStart
  let utility := x.forSale && !x.ownOrTenantOnly && !x.boardReclassifiesPurchaser
  let bill := x.supply.bind fun u => (Utilities.electricity u).toOption
  let k := bill.bind (·.dueHundredthsCent)
  let file := utility || (x.buyerUnpaid && k.any (· > 0))
  { localScale := localScale
    timber := timberBill
    proposedPerThousand := rate
    officerCents := x.officer.map (ExciseSecurity.officerRisk x.closed x.controlledWhenDue x.intentional x.conscious x.voluntary)
    timberDeposit := fund
    distributable := balance
    countyFraction := balance.bind (fun n => countyYieldShare y n x.county x.certifiedOrigins x.countyGuarantees)
    stateDistribution := if y < 1983 then none else some (if x.november then ⟨y,11,30⟩ else ⟨y+1,5,31⟩)
    countyDistribution := (x.countyReceived.filter (·.valid)).map (California.Statute.plusDays 10)
    districtFractions := Utilities.apportion x.countyReceivedDollars x.districtGuarantees
    utility := utility
    power := bill
    rateAnnual := Utilities.annual x.fixedMicrodollars x.novemberMicrodollars
    waiverDeductionRecovery := k.map fun h => Utilities.writtenOff h (if utility && x.chargedOffGAAP then x.gaapWrittenOff else 0) x.previouslyPaid x.subsequentlyRecovered
    energyFiling := (x.supply.filter fun u => u.periodBegins.valid && file).map (fun u => Procedure.monthEndAfter (HistoricalLevies.quarterLast u.periodBegins) 1)
    programBudget := x.energyFund-x.energyRefunds
    conferenceCompliance := x.independentReviewer && x.convenientBoardOffice && x.reasonableTime && (!x.recorded || (x.advanceNotice && x.rightToCopy)) && x.advisedOfAgent }

def applyFileTimberPower (x : TimberPowerData) := some (fileTimberPower x)
def mixedForest (excess : Nat) : TimberPowerData :=
  {trees := some (Utilities.harvest excess), supply := some (Utilities.billed 0),
   firstDelivery := some ⟨2025,8,1⟩, conversionValidated := true, buyerUnpaid := true,
   novemberMicrodollars := 300, fundFiscalStart := 2025, certifiedOrigins := [3,2],
   deposited := some ⟨2025,9,30⟩, collected := 123456}

theorem harvest_and_billing_boundaries :
    (fileTimberPower (mixedForest 0)).timber.map (·.exemptLow) = some true ∧
    (fileTimberPower (mixedForest 1)).timber.map (·.exemptLow) = some false ∧
    (fileTimberPower (mixedForest 0)).energyFiling = some ⟨2025,7,31⟩ ∧
    countyYieldShare 1983 100 0 [1,3] [1,1] = some (600,16) ∧
    countyYieldShare 1984 100 0 [1,3] [] = some (100,4) := by decide +kernel

def timberPower38104Rows (x : TimberPowerData) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (x.trees.any (fun z => Utilities.owns z.owner))],
   [ok (x.trees.any (fun z => z.owner.ownLandScaledContract && !z.owner.passageOfTitleClause))]]

def timberPower38108Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day (x.trees.map (fun z => z.scaleDate))],
   [ok v.localScale]]

def timberPower38109Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let ok (b : Bool) := traceIf b "Applicable"

  [[fractionProjection v.timber (fun z => (z.immediateHarvestMilliCents,100000))],
   [ok (x.christmasTrees && x.nearestMarketPrice && x.minimumQuoteLot ≥ 100)],
   [ok x.conversionValidated]]

def timberPower38116Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.timber.any (fun z => z.exemptLow))],
   [fractionProjection v.timber (fun z => (z.millionthsCent,100000000))]]

def timberPower38202Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[num v.proposedPerThousand],
   [ok x.uniformlyTaxedExcluded],
   [ok x.landOnlyExcluded],
   [ok (x.adjustmentYear == 1981)]]

def timberPower38204Rows (x : TimberPowerData) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day (x.trees.map (fun z => if z.scaleDate.month > 6 then ⟨z.scaleDate.year,6,30⟩ else ⟨z.scaleDate.year-1,12,31⟩))],
   [ok x.approvedDamageAdjustment]]

def timberPower38574Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let ok (b : Bool) := traceIf b "Applicable"

  [[centProjection v.officerCents (fun z => z)],
   [ok x.controlledWhenDue],
   [ok (x.intentional && x.conscious && x.voluntary)],
   [traceIf (v.officerCents.any (· > 0)) "Chapters 5 and 6 determination and collection"]]

def timberPower38903Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let receipt (before : Bool) := cashProjection (v.timberDeposit.filter fun _ => x.deposited.any fun d => decide (d.stamp < 19830801) == before) Int.ofNat

  [[receipt true],
   [receipt false]]

def timberPower38904Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let val (b : Bool) (n : Nat) := valueIf b n
  let y := x.fundFiscalStart

  [[cashProjection v.timberDeposit (fun z => z)],
   [val true x.boardCosts],
   [val (y == 1975 || y == 1976) 467930],
   [ratioIf (y > 1976) x.boardCosts 2],
   [val true x.foresterCosts],
   [val (y == 1975 || y == 1976) 13500],
   [val (y > 1976) x.foresterCosts],
   [cashProjection v.distributable (fun z => z)],
   [val true x.refunds]]

def timberPower40010Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.utility],
   [ok x.boardReclassifiesPurchaser]]

def timberPower40016Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[fractionProjection (v.power.bind (·.dueHundredthsCent)) (fun z => (z,10000))],
   [num v.rateAnnual]]

def timberPower40023Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x

  [[fractionProjection v.waiverDeductionRecovery (fun z => (z.2.1,10000)), fractionProjection v.waiverDeductionRecovery (fun z => (z.2.2,10000))],
   [traceIf v.utility "Board uncollectible-account rules and remittance on first return after collection"]]

def timberPower40061Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[day v.energyFiling],
   [ok (v.energyFiling.isSome && x.authorizedAuthenticated)]]

def timberPower40182Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true v.programBudget],
   [ok x.ongoingEnergyPurpose],
   [ok x.budgetAct]]

def timberPower40208Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok v.conferenceCompliance],
   [ok (x.convenientBoardOffice && x.reasonableTime)],
   [ok (!x.recorded || (x.advanceNotice && x.rightToCopy))],
   [ok x.advisedOfAgent]]

def timberPower38101_5Rows (x : TimberPowerData) : TradeRows :=


  [[traceIf x.trees.isSome "Renewable timberlands"],
   [traceIf x.trees.isSome "Timber products, recreation, local economies and scenic value"],
   [traceIf x.trees.isSome "Prudent management balancing environmental and harvest needs"],
   [traceIf x.trees.isSome "Just compensation preserved"]]

def timberPower38905_1Rows (x : TimberPowerData) : TradeRows :=
  let v := fileTimberPower x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let y := x.fundFiscalStart
  let flow := fractionProjection v.countyFraction (fun p => (p.1,p.2))

  [[day v.stateDistribution, day (v.stateDistribution.map (fun d => {d with day := 10}))],
   [ok (y == 1983), flow],
   [ok (y ≥ 1984), flow],
   [day v.countyDistribution, ok v.districtFractions.isSome],
   [traceIf (y ≥ 1983) "Final county allocation"]]

def timberPowerCalcRule (k : String) (x : TimberPowerData) : Option (Resolution TimberPowerStatement) := do
  guard (["CA:38104@RTC38104.198194715","CA:38108@RTC38108.1981714426","CA:38109@RTC38109.1976176","CA:38116@RTC38116.19985919","CA:38202@RTC38202.198126123","CA:38204@RTC38204.1994122216","CA:38574@RTC38574.198518620","CA:38903@RTC38903.1983128147","CA:38904@RTC38904.199794015","CA:40010@RTC40010.1974991","CA:40016@RTC40016.2002112455","CA:40023@RTC40023.1974991","CA:40061@RTC40061.200245916","CA:40182@RTC40182.198210679","CA:40208@RTC40208.19924389","CA:38101.5@RTC38101.5.199016005","CA:38905.1@RTC38905.1.19962482"].contains k)
  let r ← applyFileTimberPower x
  return .onlyWhen true r r

theorem timberPowerCalc_exact (k : String) (x : TimberPowerData) (r : TimberPowerStatement) :
    resolve (timberPowerCalcRule k) x = some r ↔ permits (timberPowerCalcRule k) x r :=
  prescribed_effect _ _ _

inductive TimberPowerQuestion where
  | timberPower38104 (facts : TimberPowerData)
  | timberPower38108 (facts : TimberPowerData)
  | timberPower38109 (facts : TimberPowerData)
  | timberPower38116 (facts : TimberPowerData)
  | timberPower38202 (facts : TimberPowerData)
  | timberPower38204 (facts : TimberPowerData)
  | timberPower38574 (facts : TimberPowerData)
  | timberPower38903 (facts : TimberPowerData)
  | timberPower38904 (facts : TimberPowerData)
  | timberPower40010 (facts : TimberPowerData)
  | timberPower40016 (facts : TimberPowerData)
  | timberPower40023 (facts : TimberPowerData)
  | timberPower40061 (facts : TimberPowerData)
  | timberPower40182 (facts : TimberPowerData)
  | timberPower40208 (facts : TimberPowerData)
  | timberPower38101_5 (facts : TimberPowerData)
  | timberPower38905_1 (facts : TimberPowerData)
  deriving Repr, ToJson, FromJson

def timberPowerPlan : TimberPowerQuestion → Plan TradeEffect
  | .timberPower38104 x => ⟨"CA:38104@RTC38104.198194715",timberPower38104Rows x⟩
  | .timberPower38108 x => ⟨"CA:38108@RTC38108.1981714426",timberPower38108Rows x⟩
  | .timberPower38109 x => ⟨"CA:38109@RTC38109.1976176",timberPower38109Rows x⟩
  | .timberPower38116 x => ⟨"CA:38116@RTC38116.19985919",timberPower38116Rows x⟩
  | .timberPower38202 x => ⟨"CA:38202@RTC38202.198126123",timberPower38202Rows x⟩
  | .timberPower38204 x => ⟨"CA:38204@RTC38204.1994122216",timberPower38204Rows x⟩
  | .timberPower38574 x => ⟨"CA:38574@RTC38574.198518620",timberPower38574Rows x⟩
  | .timberPower38903 x => ⟨"CA:38903@RTC38903.1983128147",timberPower38903Rows x⟩
  | .timberPower38904 x => ⟨"CA:38904@RTC38904.199794015",timberPower38904Rows x⟩
  | .timberPower40010 x => ⟨"CA:40010@RTC40010.1974991",timberPower40010Rows x⟩
  | .timberPower40016 x => ⟨"CA:40016@RTC40016.2002112455",timberPower40016Rows x⟩
  | .timberPower40023 x => ⟨"CA:40023@RTC40023.1974991",timberPower40023Rows x⟩
  | .timberPower40061 x => ⟨"CA:40061@RTC40061.200245916",timberPower40061Rows x⟩
  | .timberPower40182 x => ⟨"CA:40182@RTC40182.198210679",timberPower40182Rows x⟩
  | .timberPower40208 x => ⟨"CA:40208@RTC40208.19924389",timberPower40208Rows x⟩
  | .timberPower38101_5 x => ⟨"CA:38101.5@RTC38101.5.199016005",timberPower38101_5Rows x⟩
  | .timberPower38905_1 x => ⟨"CA:38905.1@RTC38905.1.19962482",timberPower38905_1Rows x⟩

abbrev timberPowerRule := readPlan timberPowerPlan
theorem timberPower_cases (k : String) (x : TimberPowerQuestion) (v : Judgments TradeEffect) :
    resolve (timberPowerRule k) x = some v ↔ permits (timberPowerRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
