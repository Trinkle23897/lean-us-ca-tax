import TaxLaw.PropertyExpensedAndCarried
namespace TaxLaw.ExpenseLaw
open Lean
/-- 179(b)(5). "Cargo bed" means open or designed for
    enclosure by a cap, not readily accessible from the
    passenger compartment. Linear dimensions use inches. -/
structure SUV where
  fourRoadWheelsPassengerCapable : Bool
  subject280F : Bool
  grossVehicleWeightRating : Nat
  seatsBehindDriver : Nat
  qualifyingCargoBedLength : Nat
  integratedClosedDriverAndCargo : Bool
  distanceBodyAheadOfWindshield : Nat
  deriving Repr, ToJson, FromJson

def suv (s : SUV) :=
 s.fourRoadWheelsPassengerCapable && !s.subject280F && s.grossVehicleWeightRating≤14000 &&
    s.seatsBehindDriver≤9 && s.qualifyingCargoBedLength<72 &&
    !(s.integratedClosedDriverAndCargo && s.seatsBehindDriver==0 && s.distanceBodyAheadOfWindshield≤30)

def VehicleSubject (s : SUV) :=
   s.fourRoadWheelsPassengerCapable ∧ ¬s.subject280F ∧ s.grossVehicleWeightRating≤14000 ∧
   ¬(s.seatsBehindDriver>9 ∨ s.qualifyingCargoBedLength≥72 ∨
     (s.integratedClosedDriverAndCargo ∧ s.seatsBehindDriver=0 ∧ s.distanceBodyAheadOfWindshield≤30))

theorem vehicle_exceptions (s : SUV) (v : Bool) :
    some (suv s)=some v ↔ (v ↔ VehicleSubject s) := by
  cases v <;> simp [suv,VehicleSubject] <;> grind

/-- The family rule is modified for §179(d)(2)(A).
    Noncorporate lessors can pass either the manufacture
    test or both economic tests in §179(d)(5)(B). -/
structure Acquisition where
  activeTrade : Bool
  block267WithFamilyModificationOr707b : Bool
  withinControlledGroup : Bool
  predecessorOr1014Basis : Bool
  exclusion50bOtherThanLodging : Bool
  noncorporateLessor : Bool
  madeByLessor : Bool
  leaseTermIncludingOptions : Nat
  classLifeSameUnit : Nat
  unreimbursed162OtherThanRent : Nat
  firstTwelveMonthsRent : Nat
  adjustedBusinessBasis : Nat
  substituteFromOtherProperty : Nat
  deriving Repr, ToJson, FromJson

def leaseEligible (s : Acquisition) :=
   !s.noncorporateLessor || s.madeByLessor ||
     (s.leaseTermIncludingOptions * 2 < s.classLifeSameUnit &&
       20*s.unreimbursed162OtherThanRent > 3*s.firstTwelveMonthsRent)

def expensesOnPurchase (s : Acquisition) :=
   if s.activeTrade && !s.block267WithFamilyModificationOr707b &&
        !s.withinControlledGroup && !s.predecessorOr1014Basis &&
        !s.exclusion50bOtherThanLodging && leaseEligible s then
     s.adjustedBusinessBasis-s.substituteFromOtherProperty else 0

def NewInterest (s : Acquisition) :=
   s.activeTrade ∧ ¬s.block267WithFamilyModificationOr707b ∧ ¬s.withinControlledGroup ∧
   ¬s.predecessorOr1014Basis ∧ ¬s.exclusion50bOtherThanLodging ∧
   (s.noncorporateLessor → ¬s.madeByLessor →
      2*s.leaseTermIncludingOptions<s.classLifeSameUnit ∧
      100*s.unreimbursed162OtherThanRent>15*s.firstTwelveMonthsRent)

theorem only_new_cost (s : Acquisition) (v : Nat) :
    some (expensesOnPurchase s)=some v ↔
    (NewInterest s ∧ v=s.adjustedBusinessBasis-s.substituteFromOtherProperty) ∨
    (¬NewInterest s ∧ v=0) := by
  simp [expensesOnPurchase,leaseEligible,NewInterest];grind

def cargo (inches : Nat) : SUV := ⟨true,false,9000,4,inches,false,0⟩
def leases (expense : Nat) : Acquisition :=
   ⟨true,false,false,false,false,true,false,59,120,expense,10000,50000,8000⟩

theorem line_at_lease_and_bed :
   expensesOnPurchase (leases 1500)=0 ∧ expensesOnPurchase (leases 1501)=42000 ∧
   suv (cargo 71) ∧ ¬suv (cargo 72) := by decide +kernel
end TaxLaw.ExpenseLaw
