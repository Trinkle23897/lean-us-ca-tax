import TaxLaw.AlternativeFuelElections
import TaxLaw.InterstateFuelAuthority
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
inductive RoadUseKind where
  | husbandry (farmImplementTruckOrTractor agriculturalOffRoad onlyIncidentalNearbyFarmTransfers
    registrationExempt : Bool)
  | construction (constructionEquipment withinProject onlyIncidentalHighway registrationExempt : Bool)
  | notForVehiclePropulsionHere | offHighway
  | forestRoad (usdaJurisdiction paysOrContributesConstructionOrMaintenance agreementOrPermission : Bool)
  | other
  deriving Repr, ToJson, FromJson
structure RoadUseProof where
  kind : RoadUseKind
  boardSatisfied : Bool
  deriving Repr, ToJson, FromJson
def roadUseActivity : RoadUseKind → FuelSale.ExemptActivity
  | .husbandry vehicle off transfers free => .agriculture (vehicle && off) transfers free
  | .construction equipment within incidental free => .construction (equipment && within) incidental free
  | .notForVehiclePropulsionHere => .notPropulsionWithinState
  | _ => .other
def coveredRoadUse (q : RoadUseProof) :=
  FuelSale.relievedActivity q.boardSatisfied (roadUseActivity q.kind)
def exemptOffHighwayUse (q : RoadUseProof) :=
  match q.kind with
  | .offHighway => q.boardSatisfied
  | .forestRoad usda contributes terms => usda && contributes && terms
  | _ => coveredRoadUse q
def activityClass : RoadUseKind → Nat
  | .husbandry .. => 1 | .construction .. => 2 | .notForVehiclePropulsionHere => 3 | _ => 0
def agriculturalFuelRows (src : String) (x : RoadUseProof) : Plan RegionalEffect :=
  let covered := coveredRoadUse x
  let whenUse := fun (i : Nat) => regionalRow (covered && activityClass x.kind == i)
  ⟨src,[regionalRow covered "No use tax on the quantity so established to the board's satisfaction.",
    whenUse 1 "Registration-exempt farm vehicle used off road with incidental movement between nearby farm sites.",
    whenUse 2 "Registration-exempt construction equipment within a project with incidental highway operation.",
    whenUse 3 "Purpose other than generating power to propel a motor vehicle in California."]⟩
theorem farm_exclusion_with_proof :
    coveredRoadUse ⟨.husbandry true true true true,true⟩ ∧
    !coveredRoadUse ⟨.husbandry true true true true,false⟩ ∧
    !coveredRoadUse ⟨.husbandry true true true false,true⟩ := by decide +kernel

structure ReservationSegment where
  milesFuelMilliGallons : Nat
  qualifyingLocalPublicOwnerOperates : Bool
  inCaliforniaMilitaryReservation : Bool
  inCaliforniaUSFacilityForArmedForcesIncludingResearch : Bool
  unitedStatesConstructed : Bool
  unitedStatesMaintains : Bool
  stateOrSubdivisionConstructedOrMaintains : Bool
  deriving Repr, ToJson, FromJson
def isReservation (q : ReservationSegment) :=
  q.inCaliforniaMilitaryReservation || q.inCaliforniaUSFacilityForArmedForcesIncludingResearch
def reservationRelief (q : ReservationSegment) :=
  q.qualifyingLocalPublicOwnerOperates && isReservation q &&
    q.unitedStatesConstructed && q.unitedStatesMaintains && !q.stateOrSubdivisionConstructedOrMaintains
def chargeableReservationFuel (segments : List ReservationSegment) :=
  ((segments.filter (fun q => !reservationRelief q)).map (·.milesFuelMilliGallons)).sum
def reservationRows (src : String) (segments : List ReservationSegment) : Plan FuelEffect :=
  ⟨src,[
    fuelVolumeRow true "Fuel outside this exemption on the continuous trip. Eligible federal highway portions are removed." (chargeableReservationFuel segments),
    fuelTerm (segments.any (fun x => isReservation x && x.stateOrSubdivisionConstructedOrMaintains))
      "State or locally built or maintained public highways remain taxable inside the reservation.",
    fuelTerm (segments.any (·.inCaliforniaUSFacilityForArmedForcesIncludingResearch))
      "A federal establishment used by the armed forces, including research, is within the definition."]⟩
def militaryRoadExample : ReservationSegment := ⟨18000,true,false,true,true,true,false⟩
theorem military_trip_and_local_road :
    reservationRelief militaryRoadExample ∧
    !reservationRelief {militaryRoadExample with stateOrSubdivisionConstructedOrMaintains := true} ∧
    chargeableReservationFuel [militaryRoadExample,⟨2500,true,false,false,false,false,true⟩] = 2500 := by decide +kernel

structure JetOperator where
  usesJetFuel : Bool
  propelsAircraftInCalifornia : Bool
  commonAirCarrier : Bool
  paidTransportationOfPeopleOrProperty : Bool
  publicConvenienceCertificateCaliforniaUSOrForeign : Bool
  buildsOrRebuildsCompletedAircraft : Bool
  modificationOverhaulRepairMaintenanceOrServiceBusiness : Bool
  unitedStatesArmedForces : Bool
  dealerSaleOrDealerUse : Bool
  milliGallons : Nat
  deriving Repr, ToJson, FromJson
def jetFacts (x : JetOperator) : FuelSale.JetUser :=
  ⟨x.usesJetFuel && x.propelsAircraftInCalifornia,
   x.commonAirCarrier && x.paidTransportationOfPeopleOrProperty && x.publicConvenienceCertificateCaliforniaUSOrForeign,
   x.buildsOrRebuildsCompletedAircraft || x.modificationOverhaulRepairMaintenanceOrServiceBusiness,x.unitedStatesArmedForces⟩
def jetOperatorRows (src : String) (x : JetOperator) : Plan FuelEffect :=
  let u := jetFacts x
  ⟨src,[fuelTerm (FuelSale.user u) "Aircraft jet fuel user." ++
    fuelTaxRow (FuelSale.user u && x.dealerSaleOrDealerUse) x.milliGallons (some 20),
    fuelTerm u.certificatedCommonCarrierForHire "Exclude a certificated air common carrier operating for compensation.",
    fuelTerm u.aircraftConstructionModificationMaintenanceBusiness "Exclude an aircraft construction, modification or service business.",
    fuelTerm u.usArmedForces "Exclude the United States armed forces."]⟩
def jetExample : JetOperator := ⟨true,true,true,true,false,false,false,false,true,30000⟩
theorem uncertificated_carrier_tax :
    FuelSale.jet (jetFacts jetExample) true 30 = 60 ∧
    FuelSale.jet (jetFacts {jetExample with publicConvenienceCertificateCaliforniaUSOrForeign := true}) true 30 = 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
