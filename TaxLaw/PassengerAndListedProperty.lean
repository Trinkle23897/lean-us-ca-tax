import TaxLaw.StateRecoveryAdjustments
namespace TaxLaw.ExpenseLaw
open Lean
open Machine (Car)

structure VehicleWeight where
 fourWheelsForPublicRoads : Bool
 truckOrVan : Bool
 unloadedGVW : Nat
 grossWeight : Nat
 directlyUsedBusinessAmbulanceOrHearse : Bool
 directlyUsedForTransportForHire : Bool
 regulationTruckException : Bool
 deriving Repr, ToJson, FromJson

def isPassenger (s : VehicleWeight) :=
 s.fourWheelsForPublicRoads && (if s.truckOrVan then s.grossWeight else s.unloadedGVW)≤6000 &&
 !s.directlyUsedBusinessAmbulanceOrHearse && !s.directlyUsedForTransportForHire &&
 !(s.truckOrVan && s.regulationTruckException)

theorem include_at_six_thousand (s : VehicleWeight) (v : Bool) :
   some (isPassenger s)=some v ↔
    (v ↔ s.fourWheelsForPublicRoads ∧
      (s.truckOrVan → s.grossWeight≤6000 ∧ ¬s.regulationTruckException) ∧
      (¬s.truckOrVan → s.unloadedGVW≤6000) ∧
      ¬s.directlyUsedBusinessAmbulanceOrHearse ∧ ¬s.directlyUsedForTransportForHire) := by
  cases v <;> simp [isPassenger] <;> grind

/-- Ordinary 2025 vehicle with steady use. useBP is the
    income-producing share and equals the qualified share here.
    The otherwise-allowed dollar amount already reflects use. -/
def allowedAuto (ca : Bool) (x : Car) :=
 if x.useBP≤10000 ∧ x.yearSinceService>0 then some (Machine.limitedAuto ca x) else none

def RevenueTable (ca truck bonus : Bool) : List Nat :=
 if ca then
   if truck then [4360,6900,4150,2475] else [3860,6100,3650,2175]
 else [if bonus then 20200 else 12200,19600,11800,7060]

def AutoLimits (ca : Bool) (x : Car) (v : Nat) :=
 x.useBP≤10000 ∧ x.yearSinceService>0 ∧
 ∃ limit, (RevenueTable ca x.truckOrVan (x.bonus && x.useBP>5000))[min (x.yearSinceService-1) 3]?=some limit ∧
    v≤x.otherwiseAllowed ∧ v≤(limit*x.useBP+5000)/10000 ∧
      (v=x.otherwiseAllowed ∨ v=(limit*x.useBP+5000)/10000)

theorem indexed_automobile_cap (ca : Bool) (x : Car) (v : Nat) :
    allowedAuto ca x=some v ↔ AutoLimits ca x v := by
  by_cases valid : 0<x.yearSinceService
  · have lookup :
        (RevenueTable ca x.truckOrVan (x.bonus && x.useBP>5000))[min (x.yearSinceService-1) 3]? =
            some (Machine.capAuto ca x) := by
       unfold RevenueTable Machine.capAuto
       generalize x.yearSinceService = i at *
       rcases i with _ | _ | _ | _ | i
       · omega
       all_goals cases ca <;> cases x.truckOrVan <;> simp
    simp [allowedAuto,Machine.limitedAuto,AutoLimits,valid,lookup];omega
  · simp [allowedAuto,AutoLimits,valid]

inductive AutoReference where
  | recoveryDeduction | recoveryPeriod | investmentCredit | tcja13202a
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Second fact identifies property within RTC §24356.7. -/
def revision280F (x : AutoReference × Bool) : Option Revision :=
 match x.1 with
 | .tcja13202a => some .reject13202a
 | .investmentCredit => some .disapply
 | .recoveryDeduction => if x.2 then none else some .localDepreciation
 | .recoveryPeriod => if x.2 then none else some .classLifeRange

theorem special_property_exempts_two (x : AutoReference × Bool) (v : Revision) :
  revision280F x=some v ↔
   (x.1=.tcja13202a ∧ v=.reject13202a) ∨ (x.1=.investmentCredit ∧ v=.disapply) ∨
   (¬x.2 ∧ ((x.1=.recoveryPeriod ∧ v=.classLifeRange) ∨
            (x.1=.recoveryDeduction ∧ v=.localDepreciation))) := by
  cases h : x.1 <;> simp [revision280F,h] <;> grind

def rating (truck : Bool) : VehicleWeight := ⟨true,truck,6000,7500,false,false,false⟩
def autoUse (bp : Nat) : Car := ⟨false,true,1,bp,18000⟩
end TaxLaw.ExpenseLaw
