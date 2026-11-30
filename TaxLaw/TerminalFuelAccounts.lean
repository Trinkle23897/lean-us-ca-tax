import TaxLaw.MarketEntries
import TaxLaw.FuelTradeRegistration
import TaxLaw.RetailAndRouteFuel

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive RackEvent where
  | refinery | terminal | entry | unregisteredSale | blender | countedUse | emulsionSeparation | outside
  deriving Repr, DecidableEq, ToJson, FromJson
inductive LiquidClass where
  | gasoline | aviationGas | blend | blendstock | additive | diesel | transmix
  | dieselStock | emulsion | kerosene | excluded
  deriving Repr, DecidableEq, ToJson, FromJson
inductive TaxFreeTarget where
  | other4041a1 | train | freeBus | exportOrForeignVessel | aircraft | machinery6421e2c | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure RemovalRecord where
  day : California.Date
  event : RackEvent
  fuel : LiquidClass
  gallons : Nat
  priorTaxableRemovalOrEntry : Bool := false
  bulkPipelineOrVesselToRegisteredFacility : Bool := false
  registeredShipper : Bool := false
  registeredCarrier : Bool := false
  vessel4042c1 : Bool := false
  additiveAndTaxpayerRegistered : Bool := false
  waterBps : Nat := 0
  removedToAircraftTank : Bool := false
  refuelerAtAirport : Bool := false
  compliantAirportFacilityVehicleAndOperator : Bool := false
  secureAirport : Bool := false
  commercialAfter4083Exclusions : Bool := false
  registeredAirUser : Bool := false
  nonPriorTax4041cExemption : Bool := false
  aircraftInForeignOrPossessionTrade : Bool := false
  fractional4043 : Bool := false
  target : TaxFreeTarget := .none
  treasuryUseFinding : Bool := false
  meetsAllMarkingRules : Bool := false
  mechanicallyDyed : Bool := false
  certifiedExemptArea : Bool := false
  approvedManufacturingUseAllRegistered : Bool := false
  approvedBulkDistributorToEligibleUltimateVendors : Bool := false
  exchange : RackTransfer := {}
  establishedInputTaxMills : Nat := 0
  secondTaxPaidAndPriorTaxUnrefunded : Bool := false
  inspectionRefused : Bool := false
  laterUse : Option RetailDelivery := none
  userClaim : Option FuelReimbursement := none
  deriving Repr, ToJson, FromJson

def rackShipment (x : RemovalRecord) := [.refinery,.terminal,.entry].contains x.event
def bulkSuspended (x : RemovalRecord) :=
  rackShipment x && x.bulkPipelineOrVesselToRegisteredFacility && x.registeredShipper &&
    (x.registeredCarrier || (x.event == .entry && x.vessel4042c1))
def rackTrigger (x : RemovalRecord) :=
  x.event != .outside && !bulkSuspended x && !(x.event == .unregisteredSale && x.priorTaxableRemovalOrEntry)
def airportDirect (x : RemovalRecord) :=
  x.fuel == .kerosene && x.removedToAircraftTank && (x.event == .refinery || x.event == .terminal) &&
    (!x.refuelerAtAirport || x.compliantAirportFacilityVehicleAndOperator)
def directEligible (x : RemovalRecord) :=
  airportDirect x && (!x.refuelerAtAirport || x.secureAirport)
def taxedFractional (x : RemovalRecord) :=
  beforeRoadExpiry x.day &&
    (x.fractional4043 || x.laterUse.any (fun y => fractionalRate y > 0))
def rackCommercial (x : RemovalRecord) :=
  x.commercialAfter4083Exclusions && !taxedFractional x &&
    !x.laterUse.any (fun y => fractionalNoncommercial y.eventDay y.aircraft)
def rackProduct (x : RemovalRecord) : SpecialExcise.Product :=
  match x.fuel with
  | .gasoline | .blend | .blendstock | .additive => .ordinaryGas
  | .aviationGas => .aviationGas
  | .diesel | .dieselStock | .transmix => .diesel
  | .emulsion => if x.additiveAndTaxpayerRegistered && x.waterBps ≥ 1400
      then .dieselQualifiedEmulsion else .diesel
  | .kerosene =>
    if !airportDirect x then .kerosene else
    if directEligible x && x.registeredAirUser && rackCommercial x
      then .airKeroseneRegisteredCommercial else .airKeroseneOther
  | .excluded => .notTaxableFuel
def exemptTarget (x : RemovalRecord) :=
  ![.none,.aircraft,.machinery6421e2c].contains x.target
def properDye (x : RemovalRecord) :=
  x.mechanicallyDyed || x.certifiedExemptArea || (x.fuel == .kerosene &&
    (x.approvedManufacturingUseAllRegistered || x.approvedBulkDistributorToEligibleUltimateVendors))
def blendEvidence (x : RemovalRecord) : SpecialExcise.Blended :=
  ⟨x.day,rackProduct x,rackTrigger x,x.gallons,
    x.treasuryUseFinding && exemptTarget x && x.meetsAllMarkingRules && properDye x,
    x.target == .exportOrForeignVessel,
    directEligible x && !taxedFractional x && x.nonPriorTax4041cExemption,
    x.aircraftInForeignOrPossessionTrade⟩
def rackRates (x : RemovalRecord) : Nat × Nat :=
  let rates := SpecialExcise.amountPerGallon (blendEvidence x)
  if beforeRoadExpiry x.day then rates else (min 43 rates.1,0)
def rackGross (x : RemovalRecord) := ((rackRates x).1+(rackRates x).2)*x.gallons
def rackCredit (x : RemovalRecord) :=
  if x.event == .blender || x.event == .emulsionSeparation then min (rackGross x) x.establishedInputTaxMills
  else 0
def rackBalance (x : RemovalRecord) := rackGross x - rackCredit x
def secondPaymentReturn (x : RemovalRecord) :=
  if x.secondTaxPaidAndPriorTaxUnrefunded then rackBalance x else 0

structure TerminalBill where
  mainMills : Nat
  tankMills : Nat
  priorCreditMills : Nat
  secondTaxRefundMills : Nat
  consumerRefundMills : Nat
  collectedFrom : String
  furtherCharges : Option UserFuelCharges
  deriving Repr, DecidableEq, ToJson
def payerAtRemoval (x : RemovalRecord) : String :=
  if rackBalance x == 0 then "No additional tax due"
  else if rackProduct x == .airKeroseneRegisteredCommercial then "Commercial aircraft user"
  else if x.event == .terminal && exchangeCovered x.exchange then "Exchange receiver"
  else "Taxpayer on event"
def fuelClaimMatches (x : RemovalRecord) (useClass : FuelUseClass) : Bool :=
  let p := rackProduct x
  let diesel := p == .diesel || p == .dieselQualifiedEmulsion
  let either := x.fuel == .kerosene || diesel
  match useClass with
  | .gasFarm _ | .gasOffroad _ | .gasBus _ | .gasSale4221 _ | .trainGas _ =>
    p == .ordinaryGas || p == .aviationGas
  | .aviationGas _ => p == .aviationGas
  | .dieselTrain _ | .qualifiedWaterEmulsion _ => diesel
  | .blendstockNeverUsedForFuel isDiesel => if isDiesel then diesel else p == .ordinaryGas
  | .blockedPumpKerosene | .extremeColdHeatingMix | .aircraftKerosene _ => x.fuel == .kerosene
  | .busOther4041or4081 _ | .governmentDieselOrKerosene | .exemptDieselOrKerosene _ => either
  | _ => false
def rackTax (x : RemovalRecord) : Option TerminalBill := do
  guard (x.day.valid && x.day.year ≥ 2025 && x.waterBps ≤ 10000)
  let rate := rackRates x
  let mut refund := 0
  let mut mainRecovered := false
  if let some c := x.userClaim then
    guard (c.useOrSaleDate.stamp ≥ x.day.stamp && c.quantity ≤ x.gallons &&
      !x.secondTaxPaidAndPriorTaxUnrefunded && rackCredit x == 0)
    let claim := {c with grossRateMills := rate.1+rate.2, tankRateMills := rate.2, kerosene := x.fuel == .kerosene}
    guard (refundKnown claim && fuelClaimMatches x c.fuelUse)
    refund := refundMills claim
    mainRecovered := c.quantity > 0 && refund+c.refundedOtherwiseMills ≥ rate.1*c.quantity
  let mut later := none
  if let some y := x.laterUse then
    guard (y.eventDay.stamp ≥ x.day.stamp && y.quantity ≤ x.gallons && equivalentWeight y.basis == 1 &&
      (!mainRecovered || x.userClaim.any (fun c => c.quantity == y.quantity)))
    let prior := y.unrefunded4081Main || (!mainRecovered && rate.1 > 0)
    let t ← deliveryCharge {y with
      earlier4081 := y.earlier4081 || rate.1+rate.2 > 0
      unrefunded4081Main := prior
      earlier4081Tank := y.earlier4081Tank || rate.2 > 0}
    later := some t
  return ⟨rate.1*x.gallons,rate.2*x.gallons,rackCredit x,secondPaymentReturn x,
    refund,payerAtRemoval x,later⟩

def terminalImpositionRows (x : RemovalRecord) : TradeRows :=
  let product := rackProduct x
  let rate (b : Bool) := ratioIf b (rackRates x).1 1000
  let event (k : RackEvent) := ratioIf (x.event == k) (rackBalance x) 1000
  let air := product == .airKeroseneRegisteredCommercial
  let low := !beforeRoadExpiry x.day

  List.flatten
    [[[ratioIf (rackTrigger x) (rackBalance x) 1000],
      [event .refinery],
      [event .terminal],
      [event .entry],
      [event .unregisteredSale],
      [valueIf (bulkSuspended x) 0],
      [traceIf (x.event == .entry && x.vessel4042c1) "Vessel carrier registration exception"],
      [rate true],
      [rate (product == .ordinaryGas)],
      [rate (product == .aviationGas)],
      [rate (product == .diesel || product == .kerosene)],
      [ratioIf true (rackRates x).2 1000],
      [rate (airportDirect x)],
      [rate air],
      [rate (product == .airKeroseneOther)],
      [rate (product == .dieselQualifiedEmulsion)]],
     List.replicate 11 [traceIf (airportDirect x && x.refuelerAtAirport) "Compliant airport refueler treated as terminal"],
     List.replicate 3 [traceIf (airportDirect x && x.refuelerAtAirport) "Operator reports delivery and daily accounting"],
     [[rate (x.refuelerAtAirport && airportDirect x)],
      [rate air],
      [rate (product == .airKeroseneOther)],
      [traceIf air (payerAtRemoval x)],
      [event .blender]],
     List.replicate 4 [ratioIf (x.event == .blender) (rackCredit x) 1000],
     [[event .emulsionSeparation],
      [rate low],
      [rate low],
      [traceIf false "Past period"],
      [rate low],
      [ratioIf true (rackRates x).2 1000],
      [ratioIf x.secondTaxPaidAndPriorTaxUnrefunded (secondPaymentReturn x) 1000]]]

def dieselReliefRows (x : RemovalRecord) : TradeRows :=
  let ev := blendEvidence x
  let free := SpecialExcise.dyed ev
  let waive (b : Bool) := valueIf (b && free) 0
  let air := ev.eligibleKeroseneAirUse4082e

  List.flatten
    [[[waive true],
      [waive true],
      [waive x.mechanicallyDyed],
      [waive true],
      [waive x.mechanicallyDyed],
      [waive true],
      [waive (x.target == .other4041a1)],
      [waive (x.target == .train)],
      [waive (x.target == .freeBus)],
      [traceIf (!exemptTarget x) "Outside nontaxable-use definition"]],
     List.replicate 3 [waive x.certifiedExemptArea],
     List.replicate 6 [waive (x.fuel == .kerosene && x.approvedManufacturingUseAllRegistered)],
     List.replicate 3 [waive (x.fuel == .kerosene && x.approvedBulkDistributorToEligibleUltimateVendors)],
     [[valueIf air 0],
      [valueIf air 0],
      [valueIf (air && ev.airForeignOrPossessionTrade) 0],
      [traceIf (air && x.refuelerAtAirport) "Secure terminal treatment"],
      [ratioIf free (rackRates x).2 1000],
      [valueIf (free && ev.exemptExportOrVesselDetermination) 0],
      [checkIf free "Regulatory certifications"],
      [checkIf (free && (x.target == .train || x.target == .freeBus)) "Check 4041 liability"]]]

def fuelClassesRows (x : RemovalRecord) : TradeRows :=
  let p := rackProduct x
  let fuel := p != .notTaxableFuel
  let gas := p == .ordinaryGas || p == .aviationGas
  let diesel := p == .diesel || p == .dieselQualifiedEmulsion
  let subtype (b : Bool) := traceIf b "Taxable fuel"
  let inspect (s : String) := traceIf fuel s

  [[subtype fuel],
   [subtype fuel],
   [subtype gas],
   [subtype diesel],
   [subtype (x.fuel == .kerosene)],
   [subtype gas],
   [subtype (x.fuel == .blend)],
   [subtype (x.fuel == .blendstock || x.fuel == .additive)],
   [subtype (x.fuel == .blendstock)],
   [subtype (x.fuel == .additive)],
   [subtype (x.fuel == .blendstock)],
   [subtype diesel],
   [subtype diesel],
   [subtype (x.fuel == .transmix)],
   [subtype (x.fuel == .dieselStock)],
   [subtype (x.fuel == .transmix)],
   [traceIf (rackCommercial x) "Commercial aviation"],
   [traceIf (x.event == .countedUse) "Use treated as removal"],
   [inspect "Production and storage inspection"],
   [inspect "Production and storage inspection"],
   [inspect "Equipment inspection"],
   [inspect "Samples"],
   [inspect "Records"],
   [inspect "Container detention"],
   [inspect "Inspection site"],
   [checkIf x.inspectionRefused "7342 and 6717"],
   [checkIf x.inspectionRefused "7342 and 6717"]]

def userRecoveryRows (x : RemovalRecord) : TradeRows :=
  let provision := x.userClaim.map (fun c => recoveryProvision c.fuelUse)
  let refund := (rackTax x).map (·.consumerRefundMills)
  let amount (n : Nat) := ratioIf (provision == some n && refund.isSome) (refund.getD 0 : Nat) 1000
  [[amount 6420],[amount 6421],[amount 6427]]

def rackUseSchool : RemovalRecord :=
  {day := ⟨2025,3,1⟩,event := .terminal,fuel := .diesel,gallons := 1000,
   userClaim := some (ordinaryFill (.busOther4041or4081 {busCarriage 22 with schoolStudentsOrEmployees := true}) 1 1000 244)}
def dyedRack : RemovalRecord :=
  {rackUseSchool with
   userClaim := none, target := .train, treasuryUseFinding := true, mechanicallyDyed := true,
   meetsAllMarkingRules := true,laterUse := some {truckTax with basis := .dieselTrain}}
theorem credited_bus_retains_tank :
    (rackTax rackUseSchool).map (·.consumerRefundMills) = some 243000 ∧
    rackRates dyedRack = (0,1) ∧
    ((rackTax dyedRack).bind (·.furtherCharges)).map (·.tankMills) = some 0 := by decide +kernel

def terminalFuelCalcRule (k : String) (x : RemovalRecord) : Option (Resolution TerminalBill) := do
  guard (["US:4081","US:4082","US:4083","US:4084"].contains k)
  let r ← rackTax x
  return .onlyWhen true r r

theorem terminalFuelCalc_exact (k : String) (x : RemovalRecord) (r : TerminalBill) :
    resolve (terminalFuelCalcRule k) x = some r ↔ permits (terminalFuelCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RackQuestion where
  | terminalImposition (facts : RemovalRecord)
  | dieselRelief (facts : RemovalRecord)
  | fuelClasses (facts : RemovalRecord)
  | userRecovery (facts : RemovalRecord)
  deriving Repr, ToJson, FromJson

def terminalFuelPlan : RackQuestion → Plan TradeEffect
  | .terminalImposition x => ⟨"US:4081",terminalImpositionRows x⟩
  | .dieselRelief x => ⟨"US:4082",dieselReliefRows x⟩
  | .fuelClasses x => ⟨"US:4083",fuelClassesRows x⟩
  | .userRecovery x => ⟨"US:4084",userRecoveryRows x⟩

abbrev terminalFuelRule := readPlan terminalFuelPlan
theorem terminalFuel_cases (k : String) (x : RackQuestion) (v : Judgments TradeEffect) :
    resolve (terminalFuelRule k) x = some v ↔ permits (terminalFuelRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
