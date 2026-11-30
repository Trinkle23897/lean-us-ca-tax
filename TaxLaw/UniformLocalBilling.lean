import TaxLaw.ExemptionComponents
import TaxLaw.AirportShares

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)
open Local

/-- The actual exchange period ended 2015-12-31. Supply a Finance
notice for a hypothetical date test. Rates are parts per million.
A §7202(e) event permits but does not itself effect termination. -/
structure UniformLevyEvent where
  sale : Burns
  when : Date
  financeNotice : Option Date := none
  excludedTaxInPriceCents : Nat := 0
  countyContractAndConformity : Bool := true
  cityContractAndConformity : Bool := true
  disqualifyingEvent : Option Date := none
  madeInoperative : Option Date := none
  priorRevenueAgreement : Bool := false
  deriving Repr, ToJson, FromJson

namespace UniformLevyEvent
def endOfExchange (x : UniformLevyEvent) : Date :=
  (x.financeNotice.map fun d=>qNext (California.Statute.plusDays 90 d)).getD ⟨2016,1,1⟩
def adjustment (x : UniformLevyEvent) :=
  20040701≤x.when.stamp && x.when.stamp<x.endOfExchange.stamp
def earliest (x : UniformLevyEvent) :=
  x.disqualifyingEvent.map fun d=>
    let a := California.Statute.plusDays 60 d
    if a.stamp>(qNext d).stamp then a else qNext d
def base (x : UniformLevyEvent) := x.sale.afterOtherExemptionsCents-x.excludedTaxInPriceCents
def cap (x : UniformLevyEvent) := if x.adjustment then 7500 else 10000
def input (x : UniformLevyEvent) : Burns :=
  {x.sale with cityRatePPM:=min x.cap x.sale.cityRatePPM, afterOtherExemptionsCents:=x.base}
def split (x : UniformLevyEvent) : Option Split := do
  let b := x.input
  guard (x.when.valid && x.when.year≥2004 && x.financeNotice.all (·.valid) &&
    x.excludedTaxInPriceCents≤x.sale.afterOtherExemptionsCents &&
    x.countyContractAndConformity && (x.cityContractAndConformity || x.sale.cityRatePPM==0) &&
    coveredBurns x.sale && x.disqualifyingEvent.all (·.valid))
  if let some d := x.madeInoperative then
    let cutoff ← x.earliest
    guard (d.valid && cutoff.stamp≤d.stamp && x.when.stamp<d.stamp)
  if !x.adjustment then return part15 b
  let tax := if duplicateUse b then 0 else if reduced b then 2500 else 10000
  return ⟨tax,tax-city b,city b,x.base*tax⟩
def money (x : UniformLevyEvent) (active : Bool) (rate : Split → Nat) :=
  let v := x.split.map (fun a=>x.base*rate a)
  installmentLine (active && v.any (fun c=>c%1000000==0)) (v.getD 0/1000000) ++
    missingEstimate (active && !v.any (fun c=>c%1000000==0)) "Verify operative ordinances, price, rates, agency and rounding."
def sales (x : UniformLevyEvent) : List EstimateLine :=
  let s := !x.input.useInsteadOfSale
  let r := taxLine s
  let c := x.cityContractAndConformity && x.input.cityRatePPM>0
  let price := installmentLine true x.base
  let whenDue := x.earliest
  let a := x.input
  [x.money s (·.totalPPM),x.money s (·.countyNetPPM),r "Use Part 1 and existing seller permit.",
   r "Later consistent amendments incorporated.",metTest x.countyContractAndConformity,
   quarterDate whenDue.isSome (whenDue.getD x.when),price,
   rateAtRow (s && reduced a) (if x.adjustment then 75 else 80) 100,x.money c (·.cityPPM),
   rateAtRow c a.cityRatePPM 1000000,taxLine c "Apply Part 1 locally.",taxLine c "Incorporate consistent amendments.",
   metTest c,metTest (duplicateUse a),price,metTest (s && air a a.salePrincipallyOutsideCity),
   metTest (!s && air a false)]
def uses (x : UniformLevyEvent) : List EstimateLine :=
  let a := x.input
  let s := a.useInsteadOfSale
  [x.money s (·.totalPPM),taxLine s "Substitute county as permitted subject to §6203.",
   taxLine s "Incorporate consistent amendments.",metTest (duplicateUse a),installmentLine s x.base,
   rateAtRow (s && reduced a) (if x.adjustment then 75 else 80) 100]
def transfer (x : UniformLevyEvent) : List EstimateLine :=
  let a := x.adjustment
  [metTest a,rateAtRow a 1 100,rateAtRow a 3 400,quarterDate true x.endOfExchange,
   taxLine a "Automatic, no voter action.",taxLine (a && x.priorRevenueAgreement) "Temporarily modify sharing and apply authorized replacement."]
end UniformLevyEvent

def countyCarrier (year : Nat) (petroleum : Bool) : UniformLevyEvent :=
  {sale:=transport true petroleum,when:=⟨year,12,31⟩}
theorem uniform_exchange_and_air :
    (countyCarrier 2015 true).split.map (·.totalPPM)=some 10000 ∧
    (countyCarrier 2016 true).split.map (·.totalPPM)=some 12500 ∧
    (countyCarrier 2015 false).split.map (·.totalPPM)=some 2500 ∧
    (countyCarrier 2025 false).split.map (·.totalPPM)=some 2500 := by decide +kernel

def terminalLines (a : Airport) : List EstimateLine :=
  let p := multiple a
  let kind := match a.facility with | .sfo=>1 | .ontario=>2 | .other=>0
  let b := jet a
  let s := fun (k amount : Nat)=>fractionAtRow (p && kind==k) (amount,200)
  let normal := s 0
  [metTest p,metTest a.distinctTaxingOwnerOrOperatorAndDeliveryToAircraftHere,metTest p,metTest (p && kind==0),
   normal b.deliveryCountyHalfCents ++ normal b.operatorCountyHalfCents,normal b.deliveryCityHalfCents,
   normal b.operatorCityHalfCents,metTest (p && kind>0),s 1 b.deliveryCountyHalfCents ++ s 1 b.operatorCountyHalfCents,
   metTest (p && kind==2),s 2 b.deliveryCityHalfCents,s 2 b.deliveryCountyHalfCents]

structure VehicleLeaseAddress where
  lease : VehicleUse
  nonHouseCarPassenger : Bool
  pickupRatedPounds : Option Nat
  inStateOrSubdivisionA : Bool
  dealer285 : Bool
  continuingLeaseOriginator : Bool
  retainsContracts : Bool
  receiptsHere : Nat
  excludedOptionOrCapitalPaid : Nat
  deriving Repr, ToJson, FromJson

namespace VehicleLeaseAddress
def motor (p : VehicleLeaseAddress) := p.nonHouseCarPassenger || p.pickupRatedPounds.any (fun n=>n<2000)
def receipts (p : VehicleLeaseAddress) := p.receiptsHere-p.excludedOptionOrCapitalPaid
def original (p : VehicleLeaseAddress) : Dealer :=
  {p.lease.original with
    dealer285OriginatesContinuingLeasesKeepsContracts:=p.dealer285 && p.continuingLeaseOriginator && p.retainsContracts
    annualRequiredPeriodicReceiptsCentsThisLocation:=p.receipts}
def route (p : VehicleLeaseAddress) : Option OriginalSitus := do
  let v := p.lease
  guard (p.inStateOrSubdivisionA && p.motor && v.qualifyingLeaseAndPassengerNonHouseCarOrPickupUnderOneTon &&
    v.leaseBegins.valid && v.leaseBegins.year≥1996 && p.excludedOptionOrCapitalPaid≤p.receiptsHere)
  return vehicleArea {v with original:=p.original}
def rows (p : VehicleLeaseAddress) : List EstimateLine :=
  let r := p.route
  let today := p.lease.leaseBegins.year
  let (source,name) := match r with
    | some (.lessor n)=>(1,n)
    | some (.seller n)=>(2,n)
    | some (.pool n)=>(3,n)
    | none=>(0,"")
  let t := metTest
  [t r.isSome,taxLine (source==1) name,taxLine (source==2) name,
   taxLine (r.isSome && p.lease.assignedTo.isSome) "Keep original place of use through assignment.",
   t (!p.inStateOrSubdivisionA),t (today≥1996),t (today≥1999),t p.motor,taxLine r.isSome name,
   t p.motor,t (p.original.dealer285OriginatesContinuingLeasesKeepsContracts && p.receipts≥1500000000),
   t p.continuingLeaseOriginator,t p.retainsContracts,installmentLine true p.receipts,
   installmentLine true p.excludedOptionOrCapitalPaid,taxLine (source==3) name]
end VehicleLeaseAddress

def motorLease (exclude : Nat) : VehicleLeaseAddress :=
  ⟨lessee 0 true,false,some 1999,true,true,true,true,1500000000,exclude⟩
theorem use_location_at_one_cent :
    (motorLease 0).route=some (.lessor "Fresno") ∧ (motorLease 1).route=some (.seller "Clovis") ∧
    ({motorLease 0 with pickupRatedPounds:=some 2000} : VehicleLeaseAddress).route=none := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
