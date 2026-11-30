import TaxLaw.ExemptionComponents

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def commuterCap : Nat → Option Nat
  | 2025 => some 325
  | 2026 => some 340
  | _ => none

structure CommuterMonth where
  year : Nat
  employeeExcluding401c1 : Bool
  commuteFromHome : Bool
  employerOperatedOrReimbursed : Bool
  seatsIgnoringDriver : Nat
  totalMilesExpected : Nat
  commuteMilesByEmployeeCount : List (Nat × Nat)
  publicTransitPass : Bool
  hiredCarrierPassSeats : Nat
  cashForPass : Bool
  qualifiedVoucherReadilyAvailable : Bool
  parkingAtJobOrCommuteOrigin : Bool
  nearResidence : Bool
  vehicleValue : Nat
  transitValue : Nat
  parkingValue : Nat
  deriving Repr, ToJson, FromJson

def commuterMiles132 (p : CommuterMonth) :=
  ((p.commuteMilesByEmployeeCount.filter (fun k => 2*k.1≥p.seatsIgnoringDriver)).map Prod.snd).sum

def commuterVehicle (p : CommuterMonth) :=
  p.seatsIgnoringDriver≥6 && p.totalMilesExpected>0 &&
    5*commuterMiles132 p≥4*p.totalMilesExpected

def commuteBenefits (x : CommuterMonth) : Option (Nat × Nat × Nat) := do
  let _ ← commuterCap x.year
  if !x.employeeExcluding401c1 then return (0,0,0)
  if (x.commuteMilesByEmployeeCount.map Prod.snd).sum>x.totalMilesExpected ||
      x.commuteMilesByEmployeeCount.any (fun k => k.1>x.seatsIgnoringDriver) then none
  else
    let ride := commuterVehicle x && x.commuteFromHome && x.employerOperatedOrReimbursed
    let pass := (x.publicTransitPass || x.hiredCarrierPassSeats≥6) && (!x.cashForPass || !x.qualifiedVoucherReadilyAvailable)
    return (if ride then x.vehicleValue else 0, if pass then x.transitValue else 0,
      if x.parkingAtJobOrCommuteOrigin && !x.nearResidence then x.parkingValue else 0)

def excludedCommuting (p : CommuterMonth) := do
  let (v,t,k) ← commuteBenefits p
  let m ← commuterCap p.year
  return min (v+t) m + min k m

def transport132 (x : CommuterMonth) : List EstimateLine :=
  let u := commuteBenefits x
  let (v,t,k) := u.getD (0,0,0)
  let ok := u.isSome && x.employeeExcluding401c1
  let yes := fun b => metTest (ok && b)
  let value := baseLine ok
  let cap := (commuterCap x.year).getD 0
  let exempt := knownDollars (excludedCommuting x) ++ missingEstimate u.isNone "Check mileage and year."
  let both := x.publicTransitPass || x.hiredCarrierPassSeats≥6
  [exempt,value v,value t,value k,exempt,value (min (v+t) cap),value (min k cap),
   taxUnless (ok && x.cashForPass && both) x.qualifiedVoucherReadilyAvailable "Transit pass reimbursement eligible.",
   taxLine ok "Choice alone creates no income.",yes true,yes both,yes x.publicTransitPass,yes (x.hiredCarrierPassSeats≥6),
   yes (commuterVehicle x),yes (x.seatsIgnoringDriver≥6),rateAtRow ok (commuterMiles132 x) x.totalMilesExpected,
   numbers ok (x.commuteMilesByEmployeeCount.map Prod.snd).sum,numbers ok (commuterMiles132 x),
   yes (x.parkingAtJobOrCommuteOrigin && !x.nearResidence),yes (commuterVehicle x && x.employerOperatedOrReimbursed),
   metTest x.employeeExcluding401c1,value cap,value 175,value (cap-175),numbers ok ((cap-175)/5),
   taxLine (ok && v+t+k>0) "Excess cannot use (d) or (e)."]

def monthWithRide (y miles : Nat) : CommuterMonth :=
  ⟨y,true,true,true,7,100,[(4,miles),(3,100-miles)],true,0,false,true,true,false,200,220,400⟩

theorem two_commuter_buckets (x : CommuterMonth) (n m : Nat)
    (k : commuterCap x.year=some m) (h : excludedCommuting x=some n) : n≤2*m := by
  unfold excludedCommuting at h
  cases r : commuteBenefits x with
  | none => simp [r] at h
  | some t =>
    rcases t with ⟨a,b,c⟩
    simp [r,k] at h
    omega

theorem odd_seats_and_calendar :
    excludedCommuting (monthWithRide 2025 79)=some 545 ∧
    excludedCommuting (monthWithRide 2025 80)=some 650 ∧
    excludedCommuting (monthWithRide 2026 80)=some 680 ∧
    excludedCommuting {monthWithRide 2026 80 with cashForPass:=true}=some 540 := by decide

end TaxLaw.IncomeDeductionsLaw
