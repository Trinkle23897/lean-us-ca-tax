import TaxLaw.BurnsTax
namespace TaxLaw.Local
open SourceReading Procedure Merchants Lean
inductive StoreSite where
  | outside | singlePlace | byRegulation | deliveryToAircraft
  deriving Repr, ToJson, DecidableEq
structure Delivery where
  retailerAgentOrCarrierDeliversToOutOfState : Bool
  onlyPermanentInStatePlace : Bool
  jetFuel : Bool
  stateTaxableDeliveryCharges : Nat
  priceExCharges : Nat
def atStore (s : Delivery) : StoreSite :=
  if s.retailerAgentOrCarrierDeliversToOutOfState then .outside
  else if s.jetFuel then .deliveryToAircraft
  else if s.onlyPermanentInStatePlace then .singlePlace else .byRegulation
def pointOfSale : Article "CA:7205" :=
  ⟨onFacts (fun s : Delivery => (atStore s,s.priceExCharges+s.stateTaxableDeliveryCharges))⟩
inductive Terminal where
  | sfo | ontario | other
  deriving ToJson, FromJson, Repr
structure Airport where
  distinctTaxingOwnerOrOperatorAndDeliveryToAircraftHere : Bool
  facility : Terminal
  netPart15JetTaxCents : Nat
  deliveryCityShareAtFullRateCents : Nat
  operatorCityShareAtFullRateCents : Nat
  deriving Repr, FromJson, ToJson
structure Distribution where
  deliveryCountyHalfCents : Nat
  deliveryCityHalfCents : Nat
  operatorCountyHalfCents : Nat
  operatorCityHalfCents : Nat
  deriving Repr, ToJson, DecidableEq
def multiple (s : Airport) :=
  s.distinctTaxingOwnerOrOperatorAndDeliveryToAircraftHere &&
    s.deliveryCityShareAtFullRateCents ≤ s.netPart15JetTaxCents &&
    s.operatorCityShareAtFullRateCents ≤ s.netPart15JetTaxCents
def jet (s : Airport) : Distribution :=
  let t := s.netPart15JetTaxCents
  let d := s.deliveryCityShareAtFullRateCents
  let o := s.operatorCityShareAtFullRateCents
  match s.facility with
  | .sfo => ⟨t,0,t,0⟩ -- San Mateo and City and County of San Francisco
  | .ontario => ⟨2*(t-d),2*d,0,0⟩ -- San Bernardino and Ontario
  | .other => ⟨t-d,d,t-o,o⟩
def airportTax : Article "CA:7204.03" := ⟨direct multiple jet⟩
theorem jet_balances (s : Airport) (h : multiple s) :
    (jet s).deliveryCountyHalfCents + (jet s).deliveryCityHalfCents +
    (jet s).operatorCountyHalfCents + (jet s).operatorCityHalfCents = 2*s.netPart15JetTaxCents := by
  simp only [multiple,Bool.and_eq_true,decide_eq_true_eq] at h
  cases f : s.facility <;> simp only [jet,f] <;> omega
def shares (s : Airport) : Except String Distribution := do
  if !multiple s then throw "Check multijurisdictional status, jet fuel situs, actual Part 1.5 tax and each city amount."
  return jet s
def terminal (name : Terminal) : Airport :=
  match name with
  | .sfo => ⟨true,name,25000,0,0⟩
  | _ => ⟨true,name,25000,20000,15000⟩

structure Dealer where
  californiaNewDealer426 : Bool
  dealer285OriginatesContinuingLeasesKeepsContracts : Bool
  annualRequiredPeriodicReceiptsCentsThisLocation : Nat
  cityCountyName : String
  deriving ToJson, Repr, FromJson, DecidableEq
structure VehicleUse where
  qualifyingLeaseAndPassengerNonHouseCarOrPickupUnderOneTon : Bool
  leaseBegins : Date
  original : Dealer
  originalBoughtFrom : Option Dealer
  lesseeCountyName : String
  assignedTo : Option String
  deriving ToJson, Repr, FromJson
def vehicleCompany (d : Dealer) (start : Date) :=
  (d.californiaNewDealer426 && start.year ≥ 1996) ||
  (d.dealer285OriginatesContinuingLeasesKeepsContracts && start.year ≥ 1999 &&
    d.annualRequiredPeriodicReceiptsCentsThisLocation ≥ 1500000000)
inductive OriginalSitus where
  | lessor (name : String) | seller (name : String) | pool (county : String)
  deriving Repr, DecidableEq, ToJson
def vehicleArea (v : VehicleUse) : OriginalSitus :=
  if vehicleCompany v.original v.leaseBegins then .lessor v.original.cityCountyName else
  match v.originalBoughtFrom with
  | some s => if vehicleCompany s v.leaseBegins then .seller s.cityCountyName else .pool v.lesseeCountyName
  | none => .pool v.lesseeCountyName
def carLocation : Article "CA:7205.1" :=
  ⟨direct (fun v => v.qualifyingLeaseAndPassengerNonHouseCarOrPickupUnderOneTon && v.leaseBegins.valid &&
    v.leaseBegins.year ≥ 1999) vehicleArea⟩
theorem no_move (u : VehicleUse) (buyer : String) :
    vehicleArea {u with assignedTo := some buyer} = vehicleArea u := rfl
def leaseCity (x : VehicleUse) : Except String OriginalSitus := do
  if !x.qualifyingLeaseAndPassengerNonHouseCarOrPickupUnderOneTon || !x.leaseBegins.valid ||
      x.leaseBegins.year < 1999 || x.leaseBegins.year > 2025 || x.lesseeCountyName == "" ||
      x.original.cityCountyName == "" || x.originalBoughtFrom.any (fun p => p.cityCountyName == "") then
    throw "Verify qualified lease, §7205.1(b), original business places, use tax and lessee county."
  return vehicleArea x
def lessee (cents : Nat) (newSeller : Bool) : VehicleUse :=
  ⟨true,⟨2024,5,1⟩,⟨false,true,cents,"Fresno"⟩,some ⟨newSeller,false,0,"Clovis"⟩,"Kern",none⟩
end TaxLaw.Local
