import TaxLaw.UnitOrFlat
import TaxLaw.RegionalAgencyRights
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
def dimethylProduct (p : FuelSale.Power) := p == .dme || p == .dmeLpg
structure FlatFuelElection where
  power : FuelSale.Power
  ownerOrOperator : Bool
  interstateUser : Bool
  passengerCar : Bool
  unladenPounds : Nat
  paymentDay : Date
  paidForThisVehicleCents : Nat
  additionalVehicleApprovedSamePeriod : Option Date := none
  confirmedCoveredFromFirstOfPaymentMonth : Bool := false
  deriving Repr, ToJson, FromJson
def flatPeriodAnchor (x : FlatFuelElection) := x.additionalVehicleApprovedSamePeriod.getD x.paymentDay
def flatPeriodEnd (x : FlatFuelElection) := Procedure.monthEndAfter (flatPeriodAnchor x) 11
def flatPeriodStart (x : FlatFuelElection) :=
  if x.confirmedCoveredFromFirstOfPaymentMonth then {x.paymentDay with day := 1}
  else Procedure.monthEndAfter x.paymentDay 0
def flatFuelEligible (x : FlatFuelElection) :=
  x.ownerOrOperator && x.paymentDay.valid && FuelSale.canElect x.interstateUser x.power &&
    (!dimethylProduct x.power || x.paymentDay.stamp ≥ 20210701)
def flatFuelFee (x : FlatFuelElection) : Option Nat := do
  guard (flatFuelEligible x)
  let d := flatPeriodAnchor x
  guard (d.valid && d.stamp ≤ x.paymentDay.stamp && x.paymentDay.stamp ≤ (flatPeriodEnd x).stamp)
  let monthsLeft := (d.year*12+d.month+12)-(x.paymentDay.year*12+x.paymentDay.month)
  let fee ← FuelSale.possibilities x.interstateUser x.passengerCar x.power x.unladenPounds monthsLeft
  return fee*100
def flatFuelPaid (day : Date) (x : FlatFuelElection) :=
  day.valid && (flatFuelFee x).any (fun fee => x.paidForThisVehicleCents ≥ fee) &&
    (flatPeriodStart x).stamp ≤ day.stamp && day.stamp ≤ (flatPeriodEnd x).stamp
def flatElectionRows (src : String) (x : FlatFuelElection) : Plan RegionalEffect :=
  let eligible := flatFuelEligible x
  let fee := flatFuelFee x
  let paid := fee.any (fun amount => x.paidForThisVehicleCents ≥ amount)
  ⟨src,[
    regionalRow eligible "Owner or operator may elect an annual flat tax on this fuel.",
    regionalRow eligible "Full annual fee by passenger status or unladen weight." ++
      regionalAmount eligible (FuelSale.fullFee x.passengerCar x.unladenPounds * 100),
    regionalRow eligible "An owner or operator paying for multiple vehicles may ask to align an added vehicle with the existing period." ++
      [clause fee.isSome False (.begins (flatPeriodStart x)),clause fee.isSome False (.deadline (flatPeriodEnd x)),
       clause fee.isSome False (.cents (fee.getD 0)),
       clause (eligible && fee.isNone) False (.review "Confirm the approved period for the additional vehicle."),
       clause eligible False (.review "The statute starts at month-end. Check the assigned dates for payment-month use under Publication 12.")],
    regionalRow paid "Apply the department's identification procedure for this paid vehicle.",
    regionalRow (dimethylProduct x.power) "The DME and DME-LPG options begin July 1, 2021."]⟩
def flatExample : FlatFuelElection :=
  ⟨.cng,true,false,false,6000,⟨2025,10,12⟩,3600,some ⟨2025,4,20⟩,true⟩
theorem fee_and_assigned_month :
    flatFuelFee flatExample = some 3600 ∧
    flatFuelPaid ⟨2026,3,31⟩ flatExample ∧ !flatFuelPaid ⟨2026,4,1⟩ flatExample ∧
    !flatFuelPaid ⟨2025,10,30⟩ {flatExample with confirmedCoveredFromFirstOfPaymentMonth := false} ∧
    flatFuelFee {flatExample with interstateUser := true} = none ∧
    FuelSale.fullFee true 9000 = 36 ∧ FuelSale.fullFee false 12001 = 168 := by decide +kernel

structure FuelIdentity where
  combustibleGasOrLiquid : Bool
  kindUsedInHighwayInternalCombustionEngine : Bool
  subjectToMotorExcise : Bool
  subjectToDieselExcise : Bool
  manufacturedForRacing : Bool
  usedForRacingAtTrack : Bool
  alcohol : Bool
  producedForPropulsionByFederalStandards : Bool
  deriving Repr, ToJson, FromJson
def racingOnly (x : FuelIdentity) := x.manufacturedForRacing && x.usedForRacingAtTrack
def ordinaryUseFuel (x : FuelIdentity) :=
  FuelSale.coveredAlternative (x.combustibleGasOrLiquid && x.kindUsedInHighwayInternalCombustionEngine)
    x.subjectToMotorExcise x.subjectToDieselExcise (racingOnly x)
def identityFuelRows (src : String) (x : FuelIdentity) : Plan RegionalEffect :=
  ⟨src,if src == "8657" then [
      regionalRow (x.alcohol && x.producedForPropulsionByFederalStandards)
        "Treat alcohol made for propulsion as fuel under Part 3, outside the Alcoholic Beverage Tax Law.",
      regionalRow x.alcohol "Apply the federal ATF standards for propulsion versus beverage production."]
    else [regionalRow (ordinaryUseFuel x) "Included as fuel under Part 3, irrespective of sales name.",
      regionalRow (racingOnly x) "Exclude specifically manufactured fuel used for racing at a racetrack."]⟩
def alternativeIdentity : FuelIdentity := ⟨true,true,false,false,false,false,false,false⟩
theorem racing_requires_manufacture_and_use :
    ordinaryUseFuel {alternativeIdentity with usedForRacingAtTrack := true} ∧
    !ordinaryUseFuel {alternativeIdentity with manufacturedForRacing := true, usedForRacingAtTrack := true} ∧
    !ordinaryUseFuel {alternativeIdentity with subjectToDieselExcise := true} := by decide +kernel

structure RoadwayFacts where
  publiclyMaintained : Bool
  openToPublicVehicularTravel : Bool
  privateRoad : Bool
  dedicated : Bool
  publicAuthorityAccepted : Bool
  deriving Repr, ToJson, FromJson
def qualifiesHighway (x : RoadwayFacts) :=
  x.publiclyMaintained && x.openToPublicVehicularTravel && (!x.privateRoad || (x.dedicated && x.publicAuthorityAccepted))
def useHighwayRows (src : String) (x : RoadwayFacts) : Plan RegionalEffect :=
  ⟨src,[regionalRow (qualifiesHighway x) "Highway for use-fuel purposes.",
    regionalRow (x.privateRoad && !(x.dedicated && x.publicAuthorityAccepted))
      "Public use, even with consent, does not supply dedication and acceptance."]⟩
theorem private_use_is_insufficient :
    !qualifiesHighway ⟨true,true,true,true,false⟩ ∧ qualifiesHighway ⟨true,true,true,true,true⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
