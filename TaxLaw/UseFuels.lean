import TaxLaw.FuelClassification
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
def subjectUse (caFill otherPermittedVehicle provenNotCAOperation carriedInConsumedCA : Bool) :=
 (caFill && !otherPermittedVehicle && !provenNotCAOperation) || carriedInConsumedCA
def noUseFiling (allLocalPurchasesTankByVendor privatePassengerOnly lightCommercialOnly
 privateRentedTwoAxleOnly interstateUnqualifiedTripOnly : Bool) (unladen rentalDays : Nat) :=
 allLocalPurchasesTankByVendor && (privatePassengerOnly ||
  lightCommercialOnly && unladen < 7000 ||
  privateRentedTwoAxleOnly && rentalDays ≤ 30 || interstateUnqualifiedTripOnly)
def coveredAlternative (combustibleForHighway motorFuelTax dieselTax racingMadeAndUsed : Bool) :=
 combustibleForHighway && !(motorFuelTax || dieselTax || racingMadeAndUsed)
theorem separate_levies (a b c : Bool) :
 coveredAlternative a true b c = false ∧ coveredAlternative a b true c = false := by
 simp [coveredAlternative]
inductive ExemptActivity where
 | agriculture (eligibleOffRoadEquipment incidentalMovementNearbyFarms registrationExempt : Bool)
 | construction (withinProject incidentalHighwayOnly registrationExempt : Bool)
 | notPropulsionWithinState
 | other
def relievedActivity (established : Bool) (use : ExemptActivity) : Bool :=
 established && match use with
 | .agriculture a b c | .construction a b c => a && b && c
 | .notPropulsionWithinState => true
 | .other => false
def millsHayesCents (charter : Bool) (bus : BusUse) (gallons : Nat) :=
 if exemptBus charter bus then some gallons else none
theorem one_cent_still_due (bus : BusUse) (h : includedBus bus) (n : Nat) :
 millsHayesCents false bus n = some n ∧ millsHayesCents true bus n = none := by
 simp [millsHayesCents,exemptBus,h]
def name_8601 : Article "CA:8601" :=
  ⟨CivicProperty.institution "Use Fuel Tax Law"⟩
def vehicles_8603 : Article "CA:8603" :=
  ⟨vehicle_7325.rule⟩
def alternative_8604 : Article "CA:8604" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (combustible,motorFuelTax,dieselTax,racing) := q
    coveredAlternative combustible motorFuelTax dieselTax racing)⟩
def privateRoad_8605 : Article "CA:8605" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (privateRoad,dedicated,accepted,publicMaintenance,openForVehicles) := q
    publicMaintenance && openForVehicles && (!privateRoad || (dedicated && accepted)))⟩
def person_8606 : Article "CA:8606" :=
  ⟨fuelPerson_60008.rule⟩
def uses_8607 : Article "CA:8607" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (caFill,permittedOther,provenOtherwise,consumed) := q
    subjectUse caFill permittedOther provenOtherwise consumed)⟩
def userExceptions_8608 : Article "CA:8608" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Nat × Nat × Bool =>
    let (vendorTank,passenger,light,rented,interstate,weight,days,necessaryBoardFinding) := q
    (noUseFiling vendorTank passenger light rented interstate weight days,necessaryBoardFinding))⟩
def useVendor_8610 : Article "CA:8610" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (soldAndFilledHere,privatePassenger,currentFlatFee,emblem) := q
    soldAndFilledHere && !(privatePassenger && currentFlatFee && emblem))⟩
def sale_8611 : Article "CA:8611" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (title,possession,exchangeBarter,consideration) := q
    (title || possession || exchangeBarter) && consideration)⟩
def tank_8612 : Article "CA:8612" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (suppliesPropulsion,cargo) := q
    suppliesPropulsion && !cargo)⟩
def natural_8613 : Article "CA:8613" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (naturalHydrocarbonGasOrVaporMixture,principallyMethane) := q
    naturalHydrocarbonGasOrVaporMixture && principallyMethane)⟩
def standard_8615 : Article "CA:8615" :=
  ⟨onFacts (fun q : Nat × Int =>
    let (psiHundredths,fahrenheit) := q
    psiHundredths == 1473 && fahrenheit == 60)⟩
def interstate_8619 : Article "CA:8619" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (caPropulsion,crossBorder) := q
    caPropulsion && crossBorder)⟩
def interstateRig_8620 : Article "CA:8620" :=
  ⟨onFacts qualified⟩
def pleasureRig_8621 : Article "CA:8621" :=
  ⟨onFacts rv⟩
def relieved_8652 : Article "CA:8652" :=
  ⟨onFacts (fun q : Bool × ExemptActivity =>
    let (proven,x) := q
    relievedActivity proven x)⟩
def offRoad_8653 : Article "CA:8653" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (established,offHighwayVehicle) := q
    established && offHighwayVehicle)⟩
def forest_8653_1 : Article "CA:8653.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (usdaJurisdiction,contributesConstructionOrMaintenance,byAgreementOrPermission) := q
    usdaJurisdiction && contributesConstructionOrMaintenance && byAgreementOrPermission)⟩
def military_8654 : Article "CA:8654" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (localPublicOwnedAndOperated,federalBuiltAndMaintainedInCAReservation,stateOrLocalRoad,total,eligiblePortion) := q
    if localPublicOwnedAndOperated && federalBuiltAndMaintainedInCAReservation && !stateOrLocalRoad then total-eligiblePortion else total)⟩
def transit_8655 : Article "CA:8655" :=
  ⟨onFacts (fun q : Bool × BusUse × Nat =>
    let (charter,x,gallons) := q
    millsHayesCents charter x gallons)⟩
def reimburse_8655_5 : Article "CA:8655.5" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (fiscalStartYear,boardSchoolLossDollars) := q
    if fiscalStartYear≥1984 then boardSchoolLossDollars+(if fiscalStartYear==1984 then 435000 else 0) else 0)⟩
def alcoholUse_8657 : Article "CA:8657" :=
  ⟨direct (fun determinedPropulsionUnderFederalStandards : Bool => determinedPropulsionUnderFederalStandards) (fun _ => "Tax under Use Fuel Tax Law. Alcoholic Beverage Tax Law excluded.")⟩
def interstateRule_8691 : Article "CA:8691" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (interstateUser,day) := q
    interstateUser && day.valid && day.stamp≥19960101)⟩
end TaxLaw.FuelSale
