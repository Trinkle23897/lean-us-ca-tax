import TaxLaw.DatedCaliforniaFuelRates
import TaxLaw.FuelClassification
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive LocalBusOwner where
  | district | authority | city | county | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive TransitService where
  | publicSystem (owner : LocalBusOwner) (operatesLocalSystemDirectlyOrByOwnedNonprofit : Bool)
  | privateAgreement (serviceForAuthorizedAgency generalFranchise : Bool) (signed : Date)
  | passengerStage (regulatedByPUC exclusivelyLocalOrCloseCities : Bool) (oneWayFeet : Nat)
  | cityCarrier (fixedOrRegular singleCityLines outsideStageJurisdiction : Bool) (inCityFeet allFeet : Nat)
  | school (districtCollegeOrCountySuperintendent controlsBuses carriesPupils : Bool)
  | schoolContract (coveredSchoolAgency pupilService : Bool) (signed : Date)
  | other
  deriving Repr, ToJson, FromJson
structure TransitUse where
  day : Date
  service : TransitService
  passengerVehiclePropulsion : Bool
  forHireCompensationOrProfit : Bool
  consumedDuringService : Bool
  charterCarrier5360 : Bool
  service5353aOrE : Bool
  contractButNotCommonCarriage : Bool
  milliGallons : Nat
  deriving Repr, ToJson, FromJson
def isCharterTransit (x : TransitUse) :=
  x.charterCarrier5360 || (x.service5353aOrE && x.contractButNotCommonCarriage)
def serviceCategory : TransitService → Nat
  | .publicSystem .. => 1 | .privateAgreement .. => 2 | .passengerStage .. => 3
  | .cityCarrier .. => 4 | .school .. => 5 | .schoolContract .. => 6 | .other => 0
def eligibleCountyTransit (motor : Bool) (d : Date) :=
  !motor && d.valid && d.stamp ≥ 20260101
def busUseFacts (motor : Bool) (x : TransitUse) : FuelSale.BusUse :=
  match x.service with
  | .publicSystem owner localService =>
    let covered := owner != .other && (owner != .county || eligibleCountyTransit motor x.day)
    .publicTransit covered localService
  | .privateAgreement services franchise d =>
    .privateTransit (services && d.stamp ≤ x.day.stamp) franchise d
  | .passengerStage regulated localService feet =>
    .passengerStage regulated localService x.forHireCompensationOrProfit feet
  | .cityCarrier fixed city noStage inside total => .cityCommon fixed city noStage inside total
  | .school agency controls pupils => .schoolAuthority (agency && controls && !motor) pupils
  | .schoolContract agency pupils d =>
    .privateSchoolService (agency && !motor && d.stamp ≤ x.day.stamp) pupils d
  | .other => .other
def transitExempt (motor : Bool) (x : TransitUse) :=
  x.day.valid && x.consumedDuringService && (!motor || (x.passengerVehiclePropulsion && x.forHireCompensationOrProfit)) &&
    FuelSale.exemptBus (isCharterTransit x) (busUseFacts motor x)
def transitOperationRows (src : String) (x : TransitUse) : Plan FuelEffect :=
  let motor := src == "8101.6"
  let exempt := transitExempt motor x
  let byGroup := fun (n : Nat) => fuelTerm (exempt && serviceCategory x.service == n)
  let primary := if motor then
    fuelTerm x.passengerVehiclePropulsion "Passenger propulsion is limited to the specified six-cent-per-gallon refund for eligible transport." ++
    [clause exempt False (.microDollars (60*x.milliGallons))]
    else fuelTerm exempt (if src == "8655" then "Exempt use fuel for local transit." else "Exempt diesel bus operation.")
  let core := [
    primary,
    byGroup 1 "Eligible local transit system operated by its owner or wholly owned nonprofit." ++
      fuelTerm (!motor && x.day.stamp < 20260101) "The county ownership extension becomes operative January 1, 2026.",
    byGroup 2 "Private service for an authorized agency under a non-franchise contract entered after January 1, 1979.",
    byGroup 3 "PUC passenger stage, paid local or nearby-city service and a one-way line of at most 50 miles.",
    byGroup 4 "Qualifying common carrier on fixed or regular city lines with at least 98% of mileage in one city."]
  let school := [
    byGroup 5 "School district, community college district or county school superintendent controls the buses for pupil activities.",
    byGroup 6 "Pupil transportation under a qualifying school agreement entered after September 30, 1984."]
  let charter := fuelTerm (isCharterTransit x) "Exclude charter-party carriers and the specified contract-carriage services."
  let privatePurpose := fuelTerm true "Limit private-provider relief to fuel consumed providing these public passenger services, including vehicles other than buses."
  let privilege := fuelTerm exempt "Pay one cent per exempt gallon to the department as a tax for the highway privilege." ++
    [clause exempt False (.microDollars (10*x.milliGallons))]
  ⟨src,if src == "8655" then [fuelTerm true "Mills-Hayes Act."] ++ core ++ school ++
      [privilege,charter,fuelTerm true "Support improvement of local transit and access to workplaces.",privatePurpose]
    else if motor then core ++ [charter,privatePurpose] else core ++ school ++ [charter]⟩
def transitExample (motor : Bool) : TransitUse :=
  ⟨⟨2026,1,1⟩,.publicSystem (if motor then .city else .county) true,true,true,true,false,false,false,500000⟩
theorem county_transit_starts_2026 :
    let q := transitExample false
    transitExempt false q ∧ !transitExempt false {q with day := ⟨2025,12,31⟩} ∧
    !transitExempt true q ∧ !transitExempt false {q with charterCarrier5360 := true} ∧
    transitExempt true {q with service := .cityCarrier true true true 980 1000} ∧
    !transitExempt true {q with service := .passengerStage true true 264001} := by decide +kernel
structure TransitLoss where
  fiscalYearStart : Nat
  agencyEstablishedSchoolExemptionLossCents : Nat
  deriving Repr, ToJson, FromJson
def specialBusTransfer (year : Nat) := if year == 1984 then 43500000 else 0
def schoolTransitTransferRows (src : String) (q : TransitLoss) : Plan Effect :=
  let year := q.fiscalYearStart
  ⟨src,[
    [clause (year ≥ 1984) False (.instruction "Controller transfers the annual exemption loss from the General Fund to the Transportation Tax Fund Highway Users Tax Account."),
     clause (year ≥ 1984) False (.cents q.agencyEstablishedSchoolExemptionLossCents)],
    [clause (year == 1984) False (.instruction "Make this additional transfer on January 1, 1985."),
     clause (year == 1984) False (.cents (specialBusTransfer year))]]⟩
theorem school_loss_extra_once (year : Nat) (later : year > 1984) :
    specialBusTransfer year = 0 := by simp [specialBusTransfer]; omega
end TaxLaw.StateProcedureLaw
