import TaxLaw.MarketEntries
import TaxLaw.FederalTrustReceipts

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive RoadGrant where
  | none | general2 | tank3 | year2013 | year2014 | general5 | tank6 | general7 | general8 | fast2015 | fast2016 | fast2017 | general10 | general11
  deriving Repr, DecidableEq, ToJson, FromJson

inductive TransitFuel where
  | ordinary | partialAlcohol | lng | lpg | cng
  deriving Repr, DecidableEq, ToJson, FromJson

inductive RoadExcise where
  | sale4041 | vehicle | tire | motor4081 | highwayUse | none
  deriving Repr, DecidableEq, ToJson, FromJson

def roadCapital : RoadGrant → Nat × Nat
  | .none => (0,0)
  | .general2 => (14700000000,4800000000)
  | .tank3 => (2400000000,0)
  | .year2013 => (6200000000,0)
  | .year2014 => (10400000000,2200000000)
  | .general5 => (7765000000,2000000000)
  | .tank6 => (1000000000,0)
  | .general7 => (6068000000,2000000000)
  | .general8 => (51900000000,18100000000)
  | .fast2015 => (100000000,0)
  | .fast2016 => (100000000,0)
  | .fast2017 => (100000000,0)
  | .general10 => (10400000000,3200000000)
  | .general11 => (90000000000,28000000000)

-- The December 12, 2026 endpoint applies only under the 2026 extension.
def transportationCutoff (extension2026 : Bool) : Nat :=
  if extension2026 then 20261212 else 20261001

def transitRate : TransitFuel → Nat
  | .ordinary => 286
  | .partialAlcohol => 143
  | .lng => 186
  | .lpg => 213
  | .cng => 971

structure RoadLedger where
  receiptDay : California.Date
  liabilityDay : California.Date
  levy : RoadExcise
  collectedBeforeFuelCreditCents : Nat
  airportPortion : Nat := 0
  lustPortion : Nat := 0
  trainPortion : Nat := 0
  penaltiesListed : Nat := 0
  safetyPenalty : Nat := 0
  safetyAward : Nat := 0
  extension2026 : Bool := false
  disallowedSpending : Bool := false
  liquidateCoveredObligation : Option California.Date := none
  authorizedHighwayOrTransit : Bool := false
  floorStockRefundHere : Nat := 0
  motorboat : Bool := false
  smallEngine : Bool := false
  landWaterAlreadyCents : Nat := 0
  transitFuel : TransitFuel := .ordinary
  taxableUnits : Nat := 0
  keroseneAGallonsWith6427 : Nat := 0
  keroseneBGallonsWith6427 : Nat := 0
  estimateAviation : Nat := 0
  massShareOfAggregateRevenueBps : Nat := 0
  potentialUnpaid : Nat := 0
  available : Nat := 0
  expectedRevenue48 : Nat := 0
  expectedTransfers48 : Nat := 0
  authorizedToStates : Nat := 0
  olderThanThreeMonths : Bool := false
  previouslyWithheld : Nat := 0
  releaseApproved : Nat := 0
  grant : RoadGrant := .none
  deriving Repr, ToJson, FromJson

def earlierBoatRate (x : RoadLedger) : Option Nat := do
  guard (x.motorboat || x.smallEngine)
  let d := x.liabilityDay.stamp
  if d < 20011001 then return 115
  if d < 20031001 then return 130
  if d < 20051001 then return 135
  none

def isRoadFuel (x : RoadLedger) := x.levy == .sale4041 || x.levy == .motor4081

def roadReceipt (x : RoadLedger) : AgencyFunds.HighwayReceipts :=
  let exemption := x.liquidateCoveredObligation.any (·.stamp < transportationCutoff x.extension2026)
  ⟨if isRoadFuel x then x.collectedBeforeFuelCreditCents else 0,
    if isRoadFuel x || x.levy == .none then 0 else x.collectedBeforeFuelCreditCents,
    x.airportPortion+x.lustPortion+x.trainPortion,x.liabilityDay.stamp < 20281001,
    x.receiptDay,x.disallowedSpending && !exemption⟩

structure RoadBudget where
  tax : Nat
  penalty : Nat
  massTransit : Nat
  authorizedSpending : Bool
  floorRefund : Nat
  landWater : Nat
  fishing : Nat
  smallEngineWetlands : Nat
  massShareTransfers : Nat
  airport : Nat
  airportAdjustment : Int
  gap : Nat
  netForecast : Nat
  withheld : Option Nat
  availableToStates : Option Nat
  restored : Nat
  oneTimeGrantDollars : Nat × Nat
  deriving Repr, DecidableEq, ToJson

def roadBudget (x : RoadLedger) : RoadBudget :=
  let d := x.receiptDay.stamp
  let r := roadReceipt x
  let accruing := !r.effectiveNonExceptedStop
  let base := if accruing && AgencyFunds.timely r then AgencyFunds.highwayBase r else 0
  let tax := ((earlierBoatRate x).map (fun rate => min base (rate*x.taxableUnits/10))).getD base
  let penalty := if accruing then x.penaltiesListed+(x.safetyPenalty-x.safetyAward) else 0
  let mass := if isRoadFuel x && x.liabilityDay.stamp > 19830331 then
    min tax (transitRate x.transitFuel*x.taxableUnits/100) else 0
  let boat := if x.motorboat && isRoadFuel x then tax else 0
  let land := if 20051001 ≤ d && d < 20281001 then min boat (100000000-x.landWaterAlreadyCents) else 0
  let small := if !x.motorboat && x.smallEngine && x.levy == .motor4081 && 19901201 ≤ d && d < 20281001 then tax else 0
  let floorAmount := if d < 20290701 then x.floorStockRefundHere else 0
  let aviation := (43*x.keroseneAGallonsWith6427+218*x.keroseneBGallonsWith6427)/10
  let gap := x.potentialUnpaid-x.available
  let receipts := x.expectedRevenue48-x.expectedTransfers48
  let reduction := gap-receipts
  let withheld := min x.authorizedToStates reduction
  let fresh := !x.olderThanThreeMonths
  ⟨tax,penalty,mass,x.authorizedHighwayOrTransit && d < transportationCutoff x.extension2026,
    floorAmount,land,boat-land,small,(floorAmount+boat)*x.massShareOfAggregateRevenueBps/10000,
    aviation,AgencyFunds.trueUp x.estimateAviation aviation,gap,receipts,
    if fresh then some withheld else none,if fresh then some (x.authorizedToStates-withheld) else none,
    min x.releaseApproved (x.previouslyWithheld-reduction),
    if accruing then roadCapital x.grant else (0,0)⟩

def roadAccounting (x : RoadLedger) : Option RoadBudget := do
  guard (x.receiptDay.valid && x.liabilityDay.valid && !(x.motorboat && x.smallEngine) &&
    x.massShareOfAggregateRevenueBps ≤ 10000)
  return roadBudget x

def motorboatAcct : RoadLedger :=
  {receiptDay := ⟨2025,6,16⟩, liabilityDay := ⟨2025,6,6⟩,levy := .motor4081,
    collectedBeforeFuelCreditCents := 1840,lustPortion := 10,taxableUnits := 100,
    motorboat := true,landWaterAlreadyCents := 99999300}
theorem conservation_limit_spills_to_sport :
    (roadBudget motorboatAcct).landWater = 700 ∧ (roadBudget motorboatAcct).fishing = 1130 ∧
    (roadBudget motorboatAcct).massTransit = 286 := by decide +kernel

def roadTransfersRows (x : RoadLedger) : TradeRows :=
  let v := roadBudget x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let r := roadReceipt x
  let a := !r.effectiveNonExceptedStop

  List.flatten
    [[[pay true v.tax],
      [pay true v.tax],
      [pay (x.levy == .sale4041) v.tax],
      [pay (x.levy == .vehicle) v.tax],
      [pay (x.levy == .tire) v.tax],
      [pay (x.levy == .motor4081) v.tax],
      [pay (x.levy == .highwayUse) v.tax],
      [pay (isRoadFuel x) x.collectedBeforeFuelCreditCents, pay true x.airportPortion],
      [pay (x.receiptDay.stamp ≥ 20281001 && AgencyFunds.timely r) v.tax],
      [ok false]],
     List.replicate 3 [pay (isRoadFuel x) x.lustPortion],
     [[pay true x.trainPortion],
      [pay (earlierBoatRate x).isSome v.tax],
      [pay (earlierBoatRate x == some 115) v.tax],
      [pay (earlierBoatRate x == some 130) v.tax],
      [pay (earlierBoatRate x == some 135) v.tax],
      [pay a x.penaltiesListed],
      [pay a (x.safetyPenalty-x.safetyAward)],
      [pay a (x.safetyPenalty-x.safetyAward)]],
     List.replicate 3 [pay (!a) 0],
     [[ok (x.disallowedSpending && a)],
      [ok v.authorizedSpending],
      [pay true v.floorRefund],
      [pay x.motorboat v.landWater],
      [pay x.motorboat v.landWater]],
     List.replicate 6 [pay x.motorboat v.fishing],
     [[pay x.smallEngine v.smallEngineWetlands],
      [pay x.smallEngine v.smallEngineWetlands],
      [pay true v.airport],
      [ratioIf true (43*x.keroseneAGallonsWith6427 : Nat) 1000],
      [ratioIf true (218*x.keroseneBGallonsWith6427 : Nat) 1000],
      [ratioIf true v.airportAdjustment 100],
      [countIf true 3],
      [pay true v.gap],
      [pay true v.netForecast]],
     List.replicate 3 [pay (v.gap > v.netForecast) (v.gap-v.netForecast)],
     List.replicate 3 [ratioIf (v.withheld.isSome && x.authorizedToStates > 0) (v.gap-v.netForecast : Nat) x.authorizedToStates],
     [[traceIf x.olderThanThreeMonths "New estimate required"],
      [pay v.availableToStates.isSome (v.availableToStates.getD 0)],
      [pay true v.restored],
      [pay true v.gap],
      [pay true v.gap],
      [pay true x.potentialUnpaid],
      [pay true x.available],
      [pay true v.netForecast],
      [pay true x.expectedRevenue48],
      [pay true x.expectedTransfers48]],
     List.replicate 3 [checkIf true "Assume continuation at estimate-date rates"],
     [[traceIf true "Report estimate and excess finding"],
      [pay true v.massTransit],
      [pay true v.massTransit],
      [pay (x.transitFuel == .ordinary) v.massTransit],
      [pay (x.transitFuel == .partialAlcohol) v.massTransit],
      [pay (x.transitFuel == .lng) v.massTransit],
      [pay (x.transitFuel == .lpg) v.massTransit],
      [pay (x.transitFuel == .cng) v.massTransit],
      [ok v.authorizedSpending],
      [pay v.withheld.isSome (v.withheld.getD 0)],
      [pay true v.massShareTransfers],
      [pay true v.massShareTransfers],
      [val (x.receiptDay.stamp == 19981001) 8000000000],
      [val (x.grant == .general2) (v.oneTimeGrantDollars.1+v.oneTimeGrantDollars.2)],
      [val (x.grant == .general2) v.oneTimeGrantDollars.1],
      [val (x.grant == .general2) v.oneTimeGrantDollars.2],
      [val (x.grant == .tank3) v.oneTimeGrantDollars.1],
      [val (x.grant == .year2013 || x.grant == .year2014) (v.oneTimeGrantDollars.1+v.oneTimeGrantDollars.2)],
      [val (x.grant == .year2013 || x.grant == .year2014) v.oneTimeGrantDollars.1],
      [val (x.grant == .year2013) v.oneTimeGrantDollars.1],
      [val (x.grant == .year2014) v.oneTimeGrantDollars.1],
      [val (x.grant == .year2014) v.oneTimeGrantDollars.2],
      [val (x.grant == .general5) (v.oneTimeGrantDollars.1+v.oneTimeGrantDollars.2)],
      [val (x.grant == .general5) v.oneTimeGrantDollars.1],
      [val (x.grant == .general5) v.oneTimeGrantDollars.2],
      [val (x.grant == .tank6) v.oneTimeGrantDollars.1],
      [val (x.grant == .general7) (v.oneTimeGrantDollars.1+v.oneTimeGrantDollars.2)],
      [val (x.grant == .general7) v.oneTimeGrantDollars.1],
      [val (x.grant == .general7) v.oneTimeGrantDollars.2],
      [val (x.grant == .general8) (v.oneTimeGrantDollars.1+v.oneTimeGrantDollars.2)],
      [val (x.grant == .general8) v.oneTimeGrantDollars.1],
      [val (x.grant == .general8) v.oneTimeGrantDollars.2],
      [val ([.fast2015,.fast2016,.fast2017].contains x.grant) v.oneTimeGrantDollars.1],
      [val (x.grant == .general10) (v.oneTimeGrantDollars.1+v.oneTimeGrantDollars.2)],
      [val (x.grant == .general10) v.oneTimeGrantDollars.1],
      [val (x.grant == .general10) v.oneTimeGrantDollars.2],
      [val (x.grant == .general11) (v.oneTimeGrantDollars.1+v.oneTimeGrantDollars.2)],
      [val (x.grant == .general11) v.oneTimeGrantDollars.1],
      [val (x.grant == .general11) v.oneTimeGrantDollars.2],
      [traceIf (x.grant != .none) "No fiscal year expiration"]]]

def roadTransfersLawCalcRule (k : String) (x : RoadLedger) : Option (Resolution RoadBudget) := do
  guard (["US:9503"].contains k)
  let r ← roadAccounting x
  return .onlyWhen true r r

theorem roadTransfersLawCalc_exact (k : String) (x : RoadLedger) (r : RoadBudget) :
    resolve (roadTransfersLawCalcRule k) x = some r ↔ permits (roadTransfersLawCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RoadTransfersLawQuestion where
  | roadTransfers (facts : RoadLedger)
  deriving Repr, ToJson, FromJson

def roadTransfersLawPlan : RoadTransfersLawQuestion → Plan TradeEffect
  | .roadTransfers x => ⟨"US:9503",roadTransfersRows x⟩

abbrev roadTransfersLawRule := readPlan roadTransfersLawPlan
theorem roadTransfersLaw_cases (k : String) (x : RoadTransfersLawQuestion) (v : Judgments TradeEffect) :
    resolve (roadTransfersLawRule k) x = some v ↔ permits (roadTransfersLawRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
