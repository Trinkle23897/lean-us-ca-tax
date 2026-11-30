import TaxLaw.MarketEntries
import TaxLaw.VehicleUse

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive TireEvent where
  | sale | ownRetailDelivery | importedArticle | importedBus | other
  deriving Repr, BEq, ToJson, FromJson

structure NewTires where
  event : TireEvent
  day : California.Date
  quantity : Nat
  ratedPounds : Nat
  markedHighwayAndRubber : Bool := true
  trailer : Bool := false
  solelyMobileMachinery : Bool := false
  defenseExempt : Bool := false
  bias : Bool := false
  singleDualReplacement : Bool := false
  widthHundredthsInch : Nat := 0
  steering : Bool := false
  previouslyTaxed : Bool := false
  deriving Repr, ToJson, FromJson

def tire4072 (x : NewTires) : SpecialExcise.Tire :=
  ⟨x.markedHighwayAndRubber && !x.solelyMobileMachinery,x.defenseExempt,x.bias,
    x.singleDualReplacement && x.widthHundredthsInch > 1300 && !x.steering,x.ratedPounds⟩
def taxedDelivery (x : NewTires) :=
  let t := tire4072 x
  t.highwayRubberMarked && !x.previouslyTaxed && !t.exclusiveDefenseOrCoastGuard &&
    x.event != .importedBus && x.event != .other && x.day.stamp < 20281001

-- Thousandths of a cent, matching SpecialExcise.tires.
def tireMillCharges (x : NewTires) :=
  if taxedDelivery x then x.quantity*((x.ratedPounds-3500)/10)*
    (if SpecialExcise.halfRate (tire4072 x) then 4725 else 9450) else 0
def tireUnitsEstablished (x : NewTires) :=
  x.day.valid && (!taxedDelivery x || x.ratedPounds ≤ 3500 || x.ratedPounds % 10 == 0)

def tireDispositionsRows (x : NewTires) : TradeRows :=
  let ready := tireUnitsEstablished x
  let tax (b : Bool) := ratioIf (b && ready) (tireMillCharges x) 100000

  List.flatten
    [[[tax true, checkIf (!ready) "Establish load in taxable ten-pound units"],
      [tax (x.event == .ownRetailDelivery)]],
     List.replicate 3 [tax (x.event == .importedArticle)],
     [[valueIf (x.event == .importedBus) 0],
      [valueIf (x.day.stamp ≥ 20281001) 0]]]

def tireDefinitionsRows (x : NewTires) : TradeRows :=
  let t := tire4072 x
  let highway (b : Bool) := countIf (b && t.highwayRubberMarked) x.ratedPounds

  List.flatten
    [List.replicate 3 [highway true],
     [[highway (!x.trailer)],
      [highway x.trailer],
      [traceIf x.solelyMobileMachinery "Outside highway tire definition"],
      [ratioIf (t.highwayRubberMarked && x.bias) 4725 100000],
      [ratioIf (t.highwayRubberMarked && t.nonSteeringSingleDualReplacementWidthOver13) 4725 100000]]]


inductive VehiclePurpose where
  | passenger | nonpassenger | ambulance | governmentLawEnforcement | approvedEmergency
  deriving Repr, BEq, ToJson, FromJson
structure NewPassengerCars where
  purpose : VehiclePurpose
  fourWheelsAndFuel : Bool
  publicRoadPrimary : Bool
  unloadedGrossWeight : Nat
  epaModelMPGTenths : Nat
  quantity : Nat
  manufacturedOrImported : Bool
  lengthened : Bool
  deriving Repr, ToJson, FromJson

def taxedAutomobile (x : NewPassengerCars) :=
  x.fourWheelsAndFuel && x.publicRoadPrimary && x.unloadedGrossWeight ≤ 6000 &&
    x.purpose == .passenger
def passengerTax (x : NewPassengerCars) :=
  if taxedAutomobile x && (x.manufacturedOrImported || x.lengthened)
    then x.quantity * SpecialExcise.gasTable x.epaModelMPGTenths else 0
def guzzlerSalesRows (x : NewPassengerCars) : TradeRows :=
  let ok := taxedAutomobile x
  let exempt (k : VehiclePurpose) := valueIf (x.purpose == k) 0
  let epa := ratioIf ok x.epaModelMPGTenths 10

  List.flatten
    [[[valueIf true (passengerTax x)]],
     List.replicate 3 [traceIf ok "Passenger automobile"],
     [[countIf ok x.unloadedGrossWeight],
      [exempt .nonpassenger],
      [valueIf (x.purpose != .passenger && x.purpose != .nonpassenger) 0],
      [exempt .ambulance],
      [exempt .governmentLawEnforcement],
      [exempt .approvedEmergency]],
     List.replicate 3 [epa],
     [[traceIf x.manufacturedOrImported "Manufacturer includes producer or importer"],
      [traceIf x.lengthened "Lengthening constitutes manufacture"],
      [checkIf ok "Verify EPA classification"],
      [traceIf x.fourWheelsAndFuel "Gasoline, diesel or designated additional fuel"]],
     List.replicate 3 [epa],
     [[checkIf ok "Applicable model-year testing and adjustment rules"]]]


def wideTire (steering : Bool) : NewTires :=
  {event := .ownRetailDelivery, day := ⟨2025,1,10⟩, quantity := 2, ratedPounds := 4500,
   singleDualReplacement := true, widthHundredthsInch := 1301, steering := steering}
def lastTaxedCar : NewPassengerCars := ⟨.passenger,true,true,6000,224,1,true,false⟩
theorem steering_excludes_super_single :
    tireMillCharges (wideTire false) = 945000 ∧ tireMillCharges (wideTire true) = 1890000 ∧
    tireMillCharges {wideTire false with widthHundredthsInch := 1300} = 1890000 := by decide +kernel

theorem passenger_exempt_at_twenty_two_point_five :
    passengerTax lastTaxedCar = 1000 ∧
    passengerTax {lastTaxedCar with epaModelMPGTenths := 225} = 0 := by decide +kernel
end TaxLaw.BusinessCreditsLaw
