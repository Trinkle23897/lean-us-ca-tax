import TaxLaw.MarketEntries
import TaxLaw.TaxedFuelUses
import TaxLaw.Redetermination

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

/-- One use, or sale for use, with statutory classification established.
    For LPG, LNG and CNG the quantity is hundredths of pounds, otherwise gallons. -/
inductive RetailFuelBase where
  | dieselHighway | dieselTrain | motorLiquid | lpg | coalOrBiomass
  | lng | cng | nonAvGasAircraft | naturalGasAlcohol85 (ethanol : Bool) | outside
  deriving Repr, DecidableEq, ToJson, FromJson
inductive RetailFuelRelief where
  | none | farm | offroadBusiness | exported | foreignVessel | vesselOrAircraft
  | government | nonprofitEducation | bloodCollection | aircraftMuseum | covered4261fg
  deriving Repr, DecidableEq, ToJson, FromJson
structure WaterwayFacts where
  designatedInland : Bool := false
  propertyForHire : Bool := false
  ownBusinessExceptFishCaught : Bool := false
  stateOwner : Bool := false
  highSeasDesign : Bool := false
  draftInches : Nat := 0
  primaryPassengers : Bool := false
  internationalBargeException : Bool := false
  deriving Repr, ToJson, FromJson
structure AircraftProgram where
  faaListedAndUSRegistered : Bool := false
  singleManagerOneSharedOthersOwned : Bool := false
  qualifyingPlanesNoSmallOrManagerInterest : Nat := 0
  allDryLeaseMultiYearContracts : Bool := false
  rotorcraft : Bool := false
  ownershipOrLeaseNumerator : Nat := 0
  denominator : Nat := 1
  ownerTransport : Bool := false
  forOwnerIncludingDeadhead : Bool := false
  demonstrationMaintenanceCrew : Bool := false
  otherSeparatelyBilledDeadhead : Bool := false
  deriving Repr, ToJson, FromJson
def ownerMinimum (a : AircraftProgram) :=
  a.denominator > 0 && a.ownershipOrLeaseNumerator ≤ a.denominator &&
    a.ownershipOrLeaseNumerator*(if a.rotorcraft then 32 else 16) ≥ a.denominator
def fractionalFleet (a : AircraftProgram) :=
  a.faaListedAndUSRegistered && a.singleManagerOneSharedOthersOwned &&
    a.qualifyingPlanesNoSmallOrManagerInterest ≥ 2 && a.allDryLeaseMultiYearContracts
def ownerTravel (a : AircraftProgram) :=
  fractionalFleet a && ownerMinimum a && !a.demonstrationMaintenanceCrew &&
    (a.ownerTransport || (a.forOwnerIncludingDeadhead && !a.otherSeparatelyBilledDeadhead))
def inlandTravel (w : WaterwayFacts) :=
  w.designatedInland && (w.propertyForHire || (w.ownBusinessExceptFishCaught && !w.stateOwner)) &&
    !(w.highSeasDesign && w.draftInches > 144) && !w.primaryPassengers && !w.internationalBargeException
structure RetailDelivery where
  eventDay : California.Date
  basis : RetailFuelBase
  quantity : Nat
  relief : RetailFuelRelief := .none
  sale : Bool := false
  earlierTaxableRetailSale : Bool := false
  earlierTankTax4041 : Bool := false
  earlier4081 : Bool := false
  unrefunded4081Main : Bool := false
  earlier4081Tank : Bool := false
  previouslyExemptOffRoad : Bool := false
  commercialAviation : Bool := false
  governmentRetailer : Bool := false
  bus? : Option BusService := none
  inland : WaterwayFacts := {}
  aircraft : AircraftProgram := {}
  deriving Repr, ToJson, FromJson
def equivalentWeight : RetailFuelBase → Nat
  | .lpg => 575
  | .lng => 606
  | .cng => 566
  | _ => 1
def beforeRoadExpiry (d : California.Date) := decide (d.stamp < 20281001)
def onBusRoute (x : RetailDelivery) := x.bus?.any eligibleBus
def freeBusRoute (x : RetailDelivery) := onBusRoute x && !x.bus?.any reducedBus
def fractionalNoncommercial (day : California.Date) (a : AircraftProgram) :=
  beforeRoadExpiry day && (ownerTravel a ||
    (fractionalFleet a && ownerMinimum a && a.demonstrationMaintenanceCrew))
/-- Ten-thousandths of a dollar per gallon or equivalent. -/
def retailRoadRate (x : RetailDelivery) : Nat :=
  let old := beforeRoadExpiry x.eventDay
  match x.basis with
  | .dieselHighway =>
    if x.unrefunded4081Main || freeBusRoute x then 0 else
    if !old then 430 else if onBusRoute x then 730 else 2430
  | .motorLiquid => if old then 1830 else 430
  | .lpg => 1830
  | .cng => if freeBusRoute x then 0 else 1830
  | .coalOrBiomass | .lng => 2430
  | .nonAvGasAircraft =>
    if x.unrefunded4081Main then 0 else
    if x.commercialAviation && !fractionalNoncommercial x.eventDay x.aircraft then 430 else 2180
  | .naturalGasAlcohol85 ethanol =>
    if old then (if ethanol then 1130 else 915) else (if ethanol then 430 else 215)
  | .dieselTrain | .outside => 0
def retailExemption (x : RetailDelivery) : Bool :=
  match x.relief with
  | .none => false
  | .offroadBusiness => x.basis != .nonAvGasAircraft
  | .covered4261fg | .aircraftMuseum => x.basis == .nonAvGasAircraft
  | _ => true
def mainRetail (x : RetailDelivery) :=
  if retailExemption x || (!x.sale && x.earlierTaxableRetailSale) then 0 else retailRoadRate x
def retailTank (x : RetailDelivery) :=
  if !beforeRoadExpiry x.eventDay || x.earlier4081Tank || x.earlierTankTax4041 ||
    x.relief == .exported || x.relief == .foreignVessel || (!x.sale && x.earlierTaxableRetailSale)
    then false
  else match x.basis with
    | .nonAvGasAircraft | .dieselTrain => !x.earlier4081 && !x.unrefunded4081Main
    | .lpg | .lng | .cng | .outside => false
    | _ => retailRoadRate x > 0
def waterRate (x : RetailDelivery) :=
  if x.sale || !inlandTravel x.inland then 0
  else 290 + if beforeRoadExpiry x.eventDay && !retailTank x &&
    !x.earlier4081Tank && !x.earlierTankTax4041 then 1 else 0
def fractionalRate (x : RetailDelivery) :=
  if !x.sale && ownerTravel x.aircraft && beforeRoadExpiry x.eventDay then 141 else 0
def quarterAfterFuel (d : California.Date) : California.Date :=
  Procedure.monthEndAfter ⟨d.year,3*((d.month+2)/3),1⟩ 1
structure UserFuelCharges where
  roadNumerator : Nat
  roadDenominator : Nat
  tankMills : Nat
  inlandMills : Nat
  fractionalMills : Nat
  inlandReturnNominal : Option California.Date
  deriving Repr, DecidableEq, ToJson
def deliveryCharge (x : RetailDelivery) : Option UserFuelCharges := do
  guard (x.eventDay.valid && x.eventDay.year ≥ 2025 &&
    !(fractionalRate x > 0 && waterRate x > 0) &&
    (equivalentWeight x.basis == 1 || (waterRate x == 0 && fractionalRate x == 0)))
  return ⟨mainRetail x*x.quantity,10000*equivalentWeight x.basis,
    if retailTank x then x.quantity else 0,waterRate x*x.quantity,fractionalRate x*x.quantity,
    if waterRate x > 0 then some (quarterAfterFuel x.eventDay) else none⟩
def retailFuelRows (x : RetailDelivery) : TradeRows :=
  let charge (b : Bool) := ratioIf b (mainRetail x*x.quantity : Nat) (10000*equivalentWeight x.basis)
  let per (r : RetailFuelBase) := charge (x.basis == r)
  let waived (k : RetailFuelRelief) := charge (x.relief == k)
  let tank (b : Bool) := ratioIf (retailTank x && b) x.quantity 1000
  let old := beforeRoadExpiry x.eventDay
  let diesel := x.basis == .dieselHighway || x.basis == .dieselTrain
  let gas := x.basis == .cng
  let flying := x.basis == .nonAvGasAircraft
  let motor := !diesel && !flying && !gas && x.basis != .outside
  let alcohol := x.basis == .naturalGasAlcohol85 false || x.basis == .naturalGasAlcohol85 true

  List.flatten
    [[[charge diesel],
      [charge (diesel && x.sale)],
      [charge (diesel && !x.sale)],
      [valueIf (diesel && x.unrefunded4081Main) 0],
      [charge diesel],
      [per .dieselTrain],
      [traceIf false "Inoperative period"],
      [traceIf false "Inoperative period"],
      [per .dieselTrain],
      [charge (diesel && onBusRoute x)],
      [charge (diesel && freeBusRoute x)],
      [charge motor],
      [charge (motor && x.sale)],
      [charge (motor && !x.sale)],
      [charge motor],
      [per .motorLiquid],
      [per .lpg],
      [per .coalOrBiomass],
      [per .lng],
      [ratioIf (x.basis == .lpg) x.quantity 575],
      [ratioIf (x.basis == .lng) x.quantity 606],
      [charge gas],
      [charge (gas && x.sale)],
      [charge (gas && !x.sale)],
      [charge gas],
      [charge (gas && freeBusRoute x)],
      [charge gas],
      [ratioIf gas x.quantity 566],
      [waived .offroadBusiness],
      [charge (x.previouslyExemptOffRoad && !x.sale && !retailExemption x)],
      [waived .offroadBusiness]],
     List.replicate 8 [traceIf alcohol "Blender rate provision ended in 2009"],
     [[charge flying],
      [charge (flying && x.sale)],
      [charge (flying && !x.sale)],
      [charge (flying && x.unrefunded4081Main)],
      [charge flying],
      [tank (!flying && x.basis != .dieselTrain)],
      [tank flying],
      [tank (flying && x.sale)],
      [tank (flying && !x.sale)],
      [valueIf (flying && x.earlier4081) 0],
      [tank (x.basis == .dieselTrain)],
      [tank (x.basis == .dieselTrain && x.sale)],
      [tank (x.basis == .dieselTrain && !x.sale)],
      [valueIf (x.basis == .dieselTrain && x.earlier4081) 0],
      [valueIf (!old) 0],
      [tank (retailExemption x)],
      [traceIf false "Inoperative period"],
      [waived .farm],
      [waived .farm],
      [charge (retailExemption x)],
      [waived .vesselOrAircraft, waived .foreignVessel],
      [waived .government],
      [waived .exported],
      [waived .nonprofitEducation],
      [waived .bloodCollection],
      [waived .nonprofitEducation]],
     List.replicate 5 [waived .aircraftMuseum],
     [[traceIf false "Inoperative period"],
      [charge (x.sale && x.governmentRetailer)],
      [traceIf false "Inoperative period"],
      [waived .covered4261fg],
      [charge alcohol],
      [charge (alcohol && old)],
      [charge (old && x.basis == .naturalGasAlcohol85 false)],
      [charge (old && x.basis == .naturalGasAlcohol85 true)],
      [charge (alcohol && !old)],
      [charge (!old && x.basis == .naturalGasAlcohol85 false)],
      [charge (!old && x.basis == .naturalGasAlcohol85 true)],
      [charge alcohol]]]

def waterwayFuelRows (x : RetailDelivery) : TradeRows :=
  let w := x.inland
  let rate := waterRate x
  let active := rate > 0
  let tax (b : Bool) := ratioIf b (rate*x.quantity : Nat) 1000

  [[tax active],
   [tax active],
   [ratioIf active (290*x.quantity : Nat) 1000],
   [ratioIf (rate == 291) x.quantity 1000],
   [tax active],
   [ratioIf active (290*x.quantity : Nat) 1000],
   [ratioIf (rate == 291) x.quantity 1000],
   [valueIf (active && (retailTank x || x.earlier4081Tank || x.earlierTankTax4041)) 0],
   [valueIf (!beforeRoadExpiry x.eventDay) 0],
   [valueIf (w.highSeasDesign && w.draftInches>144) 0],
   [valueIf w.primaryPassengers 0],
   [valueIf (w.stateOwner && !w.propertyForHire) 0],
   [valueIf w.internationalBargeException 0],
   [tax active],
   [tax active],
   [tax (active && w.propertyForHire)],
   [tax (active && w.ownBusinessExceptFishCaught && !w.stateOwner)],
   [tax w.designatedInland],
   [tax active],
   [dateIf active (quarterAfterFuel x.eventDay)]]

def fractionalFuelRows (x : RetailDelivery) : TradeRows :=
  let a := x.aircraft
  let tax (b : Bool) := ratioIf b (fractionalRate x*x.quantity : Nat) 1000
  let fraction (b : Bool) := ratioIf b a.ownershipOrLeaseNumerator a.denominator

  List.flatten
    [[[tax (ownerTravel a)],
      [tax a.ownerTransport],
      [tax a.forOwnerIncludingDeadhead],
      [tax (ownerTravel a)]],
     List.replicate 4 [tax a.faaListedAndUSRegistered],
     [[tax (fractionalFleet a)],
      [tax a.singleManagerOneSharedOthersOwned],
      [tax a.singleManagerOneSharedOthersOwned]],
     List.replicate 3 [countIf (a.qualifyingPlanesNoSmallOrManagerInterest≥2) a.qualifyingPlanesNoSmallOrManagerInterest],
     [[tax a.allDryLeaseMultiYearContracts],
      [tax a.allDryLeaseMultiYearContracts],
      [fraction (ownerMinimum a)],
      [fraction (ownerMinimum a)],
      [fraction (!a.rotorcraft && ownerMinimum a)],
      [fraction (a.rotorcraft && ownerMinimum a)]],
     List.replicate 5 [fraction (ownerMinimum a)],
     [[tax a.allDryLeaseMultiYearContracts],
      [valueIf a.demonstrationMaintenanceCrew 0],
      [valueIf (a.otherSeparatelyBilledDeadhead && !a.ownerTransport) 0],
      [valueIf (!beforeRoadExpiry x.eventDay) 0]]]

def truckTax : RetailDelivery :=
  {eventDay := ⟨2025,3,1⟩,basis := .dieselHighway, quantity := 500}
def inlandTax : RetailDelivery :=
  {truckTax with
   basis := .outside, earlier4081Tank := true,
   inland := {designatedInland := true, propertyForHire := true}}
def fractionalFlightTax : RetailDelivery :=
  {truckTax with
   basis := .nonAvGasAircraft,
   aircraft := ⟨true,true,2,true,false,1,16,true,false,false,false⟩}
theorem inland_does_not_repeat_tank :
    waterRate inlandTax = 290 ∧ waterRate {inlandTax with earlier4081Tank := false} = 291 ∧
    quarterAfterFuel inlandTax.eventDay = ⟨2025,4,30⟩ := by decide +kernel
theorem qualification_and_road_expiry :
    fractionalRate fractionalFlightTax = 141 ∧
    fractionalRate {fractionalFlightTax with eventDay := ⟨2028,10,1⟩} = 0 ∧
    mainRetail {truckTax with bus? := some (busCarriage 20)} = 730 := by decide +kernel

def routeChargesCalcRule (k : String) (x : RetailDelivery) : Option (Resolution UserFuelCharges) := do
  guard (["US:4041","US:4042","US:4043"].contains k)
  let r ← deliveryCharge x
  return .onlyWhen true r r

theorem routeChargesCalc_exact (k : String) (x : RetailDelivery) (r : UserFuelCharges) :
    resolve (routeChargesCalcRule k) x = some r ↔ permits (routeChargesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive FuelConsumerQuestion where
  | retailFuel (facts : RetailDelivery)
  | waterwayFuel (facts : RetailDelivery)
  | fractionalFuel (facts : RetailDelivery)
  deriving Repr, ToJson, FromJson

def routeChargesPlan : FuelConsumerQuestion → Plan TradeEffect
  | .retailFuel x => ⟨"US:4041",retailFuelRows x⟩
  | .waterwayFuel x => ⟨"US:4042",waterwayFuelRows x⟩
  | .fractionalFuel x => ⟨"US:4043",fractionalFuelRows x⟩

abbrev routeChargesRule := readPlan routeChargesPlan
theorem routeCharges_cases (k : String) (x : FuelConsumerQuestion) (v : Judgments TradeEffect) :
    resolve (routeChargesRule k) x = some v ↔ permits (routeChargesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
