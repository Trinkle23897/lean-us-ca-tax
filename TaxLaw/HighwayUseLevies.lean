import TaxLaw.MarketEntries
import TaxLaw.VehicleUse

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive RoadRelief where
  | ordinary | state | federalPermission | transitBus (fareTestBP : Nat)
  | mobileMachine | bloodCollector (firstPeriodCertified : Bool) (measuredOrExpectedBP : Nat)
  | tribal7871
  deriving Repr, BEq, ToJson, FromJson
def qualifies4483 : RoadRelief → Bool
  | .ordinary => false
  | .transitBus bp => bp ≥ 6000
  | .bloodCollector _ bp => bp ≥ 8000
  | _ => true

inductive RoadEnd where
  | sale | stolen | uneconomicToRebuild
  deriving Repr, BEq, ToJson, FromJson

structure HighwayPeriod where
  vehicle : SpecialExcise.RoadUse
  firstMonthFromJuly : Nat := 1
  endWithoutReUse : Option (RoadEnd × Nat) := none
  yearBeginningJuly : Nat := 2025
  usedOnUSHighway : Bool := true
  relief : RoadRelief := .ordinary
  actualPaidCents : Nat := 0
  countOnReturn : Nat := 1
  transferWhileSuspendedWithRequiredInformation : Bool := false
  deriving Repr, ToJson, FromJson

def taxableRoadVehicle (x : HighwayPeriod) : SpecialExcise.RoadUse :=
  {x.vehicle with
    governmentTransitQualifiedBodyOrOtherExemption :=
      !x.usedOnUSHighway || x.vehicle.governmentTransitQualifiedBodyOrOtherExemption ||
      qualifies4483 x.relief || x.yearBeginningJuly > 2029}
def period4482 (x : HighwayPeriod) := if x.yearBeginningJuly == 2029 then 3 else 12
def coveredMonths4481 (x : HighwayPeriod) :=
  let limit := period4482 x
  min limit ((x.endWithoutReUse.map Prod.snd).getD limit)+1-x.firstMonthFromJuly
def partialRoadTax (x : HighwayPeriod) :=
  (SpecialExcise.annualCents (taxableRoadVehicle x)*coveredMonths4481 x+6)/12

structure HighwayBill where
  weight : Nat
  monthsUsed : Nat
  proratedCents : Nat
  initialStatutorySuspension : Bool
  initialFormSuspension : Bool
  liabilityMovesToBuyer : Bool
  balanceOrRefundCents : Option Int
  electronic : Bool
  deriving Repr, DecidableEq, ToJson

def highwayBill (x : HighwayPeriod) : HighwayBill :=
  let v := taxableRoadVehicle x
  let normal := SpecialExcise.truckAccount v
  let charge := partialRoadTax x
  let small := !normal.exceedsActualLimit && v.endInformationFurnishedOrWaived
  let shifts := x.transferWhileSuspendedWithRequiredInformation && x.endWithoutReUse.any (fun e => e.1 == .sale)
  let paid := x.actualPaidCents
  let balance :=
    if shifts || (small && (normal.initialSuspensionStatute || paid ≥ charge)) then some (-(paid : Int))
    else if small && normal.agreedSuspension.isNone then none else some ((charge : Int)-paid)
  ⟨normal.measuredPounds,coveredMonths4481 x,charge,normal.initialSuspensionStatute,
   normal.initialSuspensionInstructions,shifts,balance,x.countOnReturn ≥ 25⟩
def settledRoad (x : HighwayPeriod) : Option HighwayBill := do
  guard (x.firstMonthFromJuly > 0 && x.firstMonthFromJuly ≤ 12 && x.vehicle.equippedVehicle > 0 &&
    x.endWithoutReUse.all (fun a => x.firstMonthFromJuly ≤ a.2 && a.2 ≤ 12))
  return highwayBill x
def roadPaymentRows (x : HighwayPeriod) : TradeRows :=
  let b := highwayBill x
  let tax := ratioIf true b.proratedCents 100

  [[tax],
   [tax],
   [countIf (x.firstMonthFromJuly > 1) b.monthsUsed],
   [countIf x.endWithoutReUse.isSome b.monthsUsed],
   [traceIf (x.endWithoutReUse.any (fun a => a.1 == .uneconomicToRebuild)) "Destroyed"],
   [ratioIf b.balanceOrRefundCents.isSome (b.balanceOrRefundCents.getD 0) 100],
   [traceIf b.electronic "Electronic filing required"],
   [valueIf (x.yearBeginningJuly > 2029 || (x.yearBeginningJuly == 2029 && x.firstMonthFromJuly > 3)) 0]]

def heavyWeightRows (x : HighwayPeriod) : TradeRows :=
  let v := x.vehicle
  let weight (n : Nat) := countIf x.usedOnUSHighway n

  [[weight (SpecialExcise.pounds v)],
   [weight (SpecialExcise.pounds v)],
   [weight (v.equippedVehicle+v.equippedNormalTrailer)],
   [weight v.equippedVehicle],
   [weight v.equippedNormalTrailer],
   [weight v.maximumCustomaryLoad],
   [checkIf x.usedOnUSHighway "Weight classes and adjustments"],
   [traceIf x.usedOnUSHighway "States and District of Columbia"],
   [traceIf x.usedOnUSHighway "States and District of Columbia"],
   [dateIf true ⟨x.yearBeginningJuly,7,1⟩],
   [traceIf x.usedOnUSHighway "Domestic public highway use"],
   [countIf (x.yearBeginningJuly ≤ 2029) (period4482 x)],
   [weight v.equippedNormalTrailer],
   [ratioIf (x.yearBeginningJuly == 2029) 25 100]]

def mileageReliefRows (x : HighwayPeriod) : TradeRows :=
  let v := taxableRoadVehicle x
  let b := highwayBill x
  let holds := b.initialStatutorySuspension
  let small := v.actual ≤ SpecialExcise.cap v && v.endInformationFurnishedOrWaived
  let k := x.relief
  let transit := match k with | .transitBus _ => true | _ => false
  let blood := match k with | .bloodCollector .. => true | _ => false
  let first := match k with | .bloodCollector t _ => t | _ => false
  let relief (flag : Bool) := valueIf (flag && qualifies4483 k) 0

  List.flatten
    [[[relief (k == .state)],
      [relief (k == .federalPermission)],
      [relief transit]],
     List.replicate 4 [traceIf holds "Collection suspended", checkIf (holds != b.initialFormSuspension) "Resolve statutory and instruction thresholds"],
     [[ratioIf (v.actual > SpecialExcise.cap v) b.proratedCents 100]],
     List.replicate 5 [valueIf (holds && small) 0],
     List.replicate 4 [ratioIf (small && x.actualPaidCents ≥ b.proratedCents) x.actualPaidCents 100],
     List.replicate 4 [traceIf b.liabilityMovesToBuyer "New owner assumes liability"],
     List.replicate 5 [countIf v.qualifyingAg (SpecialExcise.cap v)],
     [[checkIf v.qualifyingAg "Qualifying farm transport and commodity"],
      [checkIf v.qualifyingAg "Qualifying farm transport and commodity"],
      [traceIf x.usedOnUSHighway "Registered or required registrant"]],
     List.replicate 3 [ratioIf v.forestExclusiveAndRegistered 75 100],
     [[traceIf true "Repealed"],
      [relief (k == .mobileMachine)],
      [relief blood],
      [relief (blood && !first)],
      [relief (blood && first)],
      [relief blood],
      [traceIf (x.yearBeginningJuly > 2029) "State and bus provisions expired"]]]

def roadProcedureRows (x : HighwayPeriod) : TradeRows :=
  [[checkIf x.usedOnUSHighway "Subtitle F administration and penalties"],
   [valueIf (x.relief == .tribal7871) 0]]

def soldTruck : HighwayPeriod :=
  {vehicle := SpecialExcise.loaded 8000 7000 true false, firstMonthFromJuly := 4,
   endWithoutReUse := some (.sale,6), actualPaidCents := 41250, countOnReturn := 25}
def limitedRoadUse : HighwayPeriod :=
  {vehicle := SpecialExcise.loaded 5000 5000 false false}
theorem prorate_through_sale_month :
    highwayBill soldTruck = ⟨79000,3,13750,false,false,false,some (-27500),true⟩ ∧
    (highwayBill limitedRoadUse).balanceOrRefundCents = none := by decide +kernel
theorem stub_period_reduces_once :
    partialRoadTax {limitedRoadUse with yearBeginningJuly := 2029} = 13750 ∧
    partialRoadTax {limitedRoadUse with yearBeginningJuly := 2029,firstMonthFromJuly := 4} = 0 :=
  by decide +kernel

def highwayUseTaxCalcRule (k : String) (x : HighwayPeriod) : Option (Resolution HighwayBill) := do
  guard (["US:4481","US:4482","US:4483","US:4484"].contains k)
  let r ← settledRoad x
  return .onlyWhen true r r

theorem highwayUseTaxCalc_exact (k : String) (x : HighwayPeriod) (r : HighwayBill) :
    resolve (highwayUseTaxCalcRule k) x = some r ↔ permits (highwayUseTaxCalcRule k) x r :=
  prescribed_effect _ _ _

inductive HighwayUseIssue where
  | roadPayment (facts : HighwayPeriod)
  | heavyWeight (facts : HighwayPeriod)
  | mileageRelief (facts : HighwayPeriod)
  | roadProcedure (facts : HighwayPeriod)
  deriving Repr, ToJson, FromJson

def highwayUseTaxPlan : HighwayUseIssue → Plan TradeEffect
  | .roadPayment x => ⟨"US:4481",roadPaymentRows x⟩
  | .heavyWeight x => ⟨"US:4482",heavyWeightRows x⟩
  | .mileageRelief x => ⟨"US:4483",mileageReliefRows x⟩
  | .roadProcedure x => ⟨"US:4484",roadProcedureRows x⟩

abbrev highwayUseTaxRule := readPlan highwayUseTaxPlan
theorem highwayUseTax_cases (k : String) (x : HighwayUseIssue) (v : Judgments TradeEffect) :
    resolve (highwayUseTaxRule k) x = some v ↔ permits (highwayUseTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
