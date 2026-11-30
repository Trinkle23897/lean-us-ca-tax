import TaxLaw.FuelAnnualAdjustments
import TaxLaw.RoadFuelExemptions
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive FuelMeasure where
  | milliGallons (n : Nat)
  | milliCubicFeet (n : Nat) (standardPressureAndTemperature : Bool)
  | milliPounds (n : Nat) (standardPressureAndTemperature : Bool)
  deriving Repr, ToJson, FromJson
structure RoadFuelAssessment where
  day : Date
  identity : FuelIdentity
  product : FuelSale.Power
  quantity : FuelMeasure
  ethanolOrMethanol : Bool := false
  proportionGasolineOrDieselPPM : Nat := 0
  filledPropulsionTankHere : Bool := true
  otherVehicleUserHoldsPermit : Bool := false
  establishedConsumedForOtherPurpose : Bool := false
  broughtInTankAndConsumedHere : Bool := false
  relief : RoadUseProof := ⟨.other,false⟩
  reservation : Option ReservationSegment := none
  transit : Option TransitUse := none
  iftaRequiredReturn : Bool := false
  federalCut : Option FederalFuelCut := none
  election : Option FlatFuelElection := none
  writtenRepresentationOfPrepayment : Bool := false
  deriving Repr, ToJson, FromJson
def lowGasFuel (x : RoadFuelAssessment) :=
  x.ethanolOrMethanol && x.proportionGasolineOrDieselPPM ≤ 150000
def roadFuelPower (x : RoadFuelAssessment) :=
  if lowGasFuel x then FuelSale.Power.lowGasAlcohol
  else if x.product == .lowGasAlcohol then FuelSale.Power.ordinary else x.product
def roadFuelSubject (q : RoadFuelAssessment) :=
  ordinaryUseFuel q.identity && FuelSale.subjectUse q.filledPropulsionTankHere q.otherVehicleUserHoldsPermit
    q.establishedConsumedForOtherPurpose q.broughtInTankAndConsumedHere
def annualCoversUse (x : RoadFuelAssessment) :=
  x.election.any (fun q => q.power == roadFuelPower x && flatFuelPaid x.day q)
def ordinaryFederalOffset (x : RoadFuelAssessment) :=
  x.federalCut.any (fun c => federalCutApplies x.day c &&
    c.correspondingHighwayAndGuidewayAllocationCut && c.afterMills < 150)
def ordinaryRoadMills (x : RoadFuelAssessment) : Option Nat := do
  let cents ← FuelSale.ordinaryAlternative x.day false false 0
  guard (x.federalCut.all (·.effective.valid))
  if ordinaryFederalOffset x then return 10*cents + (150-(x.federalCut.map (·.afterMills)).getD 150)
  return 10*cents
def protectedFederalQuantity (x : RoadFuelAssessment) :=
  if ordinaryFederalOffset x && !x.iftaRequiredReturn then
    (x.federalCut.map (·.exemptAtCutMilliGallons)).getD 0 else 0
def specialRoadRateOn (day : Date) : FuelSale.Power → Bool
  | .lpg => day.valid && day.stamp ≥ 19660101
  | .dme | .dmeLpg => day.valid && day.stamp ≥ 20210701
  | .cng | .lng => day.valid && day.stamp ≥ 19710101
  | .lowGasAlcohol => day.valid
  | .ordinary => false
def writtenAlternativeProtection (x : RoadFuelAssessment) :=
  x.writtenRepresentationOfPrepayment && specialRoadRateOn x.day (roadFuelPower x) &&
    FuelSale.representationSafeHarbor (roadFuelPower x)
def ordinaryCharge (x : RoadFuelAssessment) (half : Bool) : Option Rat := do
  let .milliGallons n := x.quantity | none
  let mills ← ordinaryRoadMills x
  let exempt := protectedFederalQuantity x
  guard (n ≥ exempt)
  return (((n-exempt)*mills : Nat) : Rat)/(if half then 20000 else 10000)
def measuredGas (modern : Bool) (p : FuelSale.Power) (quantity : FuelMeasure) : Option Rat :=
  let per := fun (n unit : Nat) => ((FuelSale.unitPrice 18 p*n : Nat) : Rat)/(100*unit : Nat)
  match modern,p,quantity with
  | true,.cng,.milliCubicFeet n true => some (per n 126670)
  | true,.cng,.milliPounds n true => some (per n 5660)
  | true,.lng,.milliPounds n _ => some (per n 6060)
  | false,.cng,.milliCubicFeet n true => some ((7*n : Nat)/ (100000 : Rat))
  | false,.lng,.milliGallons n => some ((6*n : Nat)/ (1000 : Rat))
  | _,_,_ => none
def measuredAlternative (x : RoadFuelAssessment) : Option Rat :=
  let p := roadFuelPower x
  if !specialRoadRateOn x.day p then ordinaryCharge x false else
  match p with
  | .cng | .lng => measuredGas (x.day.stamp ≥ 20150101) p x.quantity
  | .lpg | .dme | .dmeLpg =>
    match x.quantity with | .milliGallons n => some ((6*n : Nat)/(1000 : Rat)) | _ => none
  | .lowGasAlcohol => ordinaryCharge x true
  | .ordinary => ordinaryCharge x false
def otherAlternativeRelief (x : RoadFuelAssessment) :=
  exemptOffHighwayUse x.relief || x.reservation.any reservationRelief
def roadFuelOwed (x : RoadFuelAssessment) : Option Rat := do
  guard (x.day.valid && x.proportionGasolineOrDieselPPM ≤ 1000000)
  if !roadFuelSubject x then return 0
  if !x.iftaRequiredReturn then
    if let .milliGallons gallons := x.quantity then
      guard (x.reservation.all (fun r => r.milesFuelMilliGallons == gallons))
      guard (x.transit.all (fun t => t.milliGallons == gallons))
    if otherAlternativeRelief x || annualCoversUse x then return 0
    if let some transit := x.transit then
      if transitExempt false {transit with day := x.day} then
        return (transit.milliGallons : Rat)/1000
  measuredAlternative x
def alternativeResult (active : Bool) (x : RoadFuelAssessment) : List (Norm RegionalEffect) :=
  let tax := roadFuelOwed x
  regionalRow (active && tax.isSome) "Use tax for this uniform lot in cents, after applicable relief." ++
    [clause (active && tax.isSome) False (regionalMoney (tax.getD 0)),
     clause (active && tax.isNone) False (.review "Check date, statutory measurement unit, composition and exempt quantity."),
     clause (active && x.iftaRequiredReturn) False (.instruction "Section 9425 requires claiming Chapter 2 exemptions by refund after the IFTA return.")]
def alternateGasCase : RoadFuelAssessment :=
  {day := ⟨2025,10,31⟩, identity := alternativeIdentity, product := .cng, quantity := .milliPounds 5660 true,
   writtenRepresentationOfPrepayment := true}
def ordinaryRoadCase : RoadFuelAssessment :=
  {day := ⟨2025,7,1⟩, identity := alternativeIdentity, product := .ordinary, quantity := .milliGallons 1000}
theorem pressure_mass_and_transition :
    measuredGas true .cng (.milliCubicFeet 126670 true) = measuredGas true .cng (.milliPounds 5660 true) ∧
    measuredGas true .cng (.milliCubicFeet 126670 false) = none ∧
    measuredGas true .lng (.milliPounds 6060 false) = some (1017/100) ∧
    measuredGas false .lng (.milliGallons 1000) = some 6 := by decide +kernel
theorem written_claim_versus_payment :
    let q := alternateGasCase
    writtenAlternativeProtection q ∧ roadFuelOwed q = some (887/100) ∧
    roadFuelOwed {q with election := some flatExample} = some 0 ∧
    !writtenAlternativeProtection {q with product := .lpg} := by decide +kernel
theorem alcohol_boundary_and_ifta :
    let q := {ordinaryRoadCase with ethanolOrMethanol := true, proportionGasolineOrDieselPPM := 150000}
    roadFuelOwed q = some 9 ∧ !lowGasFuel {q with proportionGasolineOrDieselPPM := 150001} ∧
    roadFuelOwed {q with relief := ⟨.offHighway,true⟩} = some 0 ∧
    roadFuelOwed {q with relief := ⟨.offHighway,true⟩, iftaRequiredReturn := true} = some 9 := by decide +kernel
end TaxLaw.StateProcedureLaw
