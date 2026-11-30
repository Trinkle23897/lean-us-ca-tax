import TaxLaw.FullGroupDenominator
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Valued factorValue Observed aggregate observations Pay Place workBase paidHere payrollValues)
open California.Enterprise (Factor)
deriving instance Repr,ToJson,FromJson for Valued,Observed,Place,Pay

/-- A disjoint bundle of real or tangible personal property at a
    valuation date. Express the rental rate for a full year. -/
structure OnBooks where
  qualifyingPropertyUsed : Bool
  inCalifornia : Bool
  basis : Valued
  deriving Repr,ToJson,FromJson

def validProperty (x : OnBooks) := !x.qualifyingPropertyUsed || x.basis.subrentAnnual≤x.basis.rentAnnual

def countedProperty (x : OnBooks) : Factor :=
  let n := if x.qualifyingPropertyUsed then factorValue x.basis else 0
  ⟨if x.inCalifornia then n else 0,n⟩

def propertyEntry (x : OnBooks) := if validProperty x then some (countedProperty x) else none

theorem net_annual_rental (x : OnBooks) (v : Factor) :
    propertyEntry x=some v ↔
    (x.qualifyingPropertyUsed → x.basis.subrentAnnual≤x.basis.rentAnnual) ∧
    v.total=(if x.qualifyingPropertyUsed then
       x.basis.originalOwnedCost+8*x.basis.rentAnnual-8*x.basis.subrentAnnual else 0) ∧
    v.here=(if x.inCalifornia then v.total else 0) := by
  cases v
  simp [propertyEntry,countedProperty,factorValue,validProperty];grind

structure Valuations where
  beginningAndEndOrEachMonth : List (List OnBooks)
  numberOfMonths : Nat
  reasonableMonthlyRequirement : Bool
  deriving Repr,ToJson,FromJson

def observed (v : Valuations) : Observed :=
  ⟨v.reasonableMonthlyRequirement,v.numberOfMonths,
    v.beginningAndEndOrEachMonth.map (fun xs => aggregate (xs.map countedProperty))⟩

def propertyPeriod (v : Valuations) :=
  let j := observed v
  if observations j && v.beginningAndEndOrEachMonth.flatten.all validProperty
  then some (aggregate j.datedAggregateValues,j.datedAggregateValues.length) else none

theorem equal_duration_denominators (x : Valuations) (v : Factor × Nat) :
   propertyPeriod x=some v ↔
     0<x.numberOfMonths ∧ x.numberOfMonths≤12 ∧
     (∀ item∈x.beginningAndEndOrEachMonth.flatten,validProperty item) ∧
     v.1=aggregate (observed x).datedAggregateValues ∧
     v.2=x.beginningAndEndOrEachMonth.length ∧
     v.2=(if x.reasonableMonthlyRequirement then x.numberOfMonths else 2) := by
  have total (t : List OnBooks) :
      (aggregate (t.map countedProperty)).here≤(aggregate (t.map countedProperty)).total := by
    apply Multistate.total_factor
    simp [countedProperty];grind
  obtain ⟨r,n⟩ := v
  simp [propertyPeriod,observations,observed,total];grind

def localService (p : Pay) := p.workedHere ∧
   (¬p.workedOutside ∨ p.outsideIncidental ∨ p.operations=.here ∨
    (p.operations=.absent ∧ p.directedFrom=.here) ∨
    (p.residesHere ∧ (p.operations=.other ∨
      (p.operations=.absent ∧ p.directedFrom∈[.other,.absent]))))
  deriving Decidable

theorem wage_location (p : Pay) (v : Bool) :
    some (paidHere p)=some v ↔ (v ↔ localService p) := by
  rw [Option.some.injEq,Bool.eq_iff_iff]
  cases a : p.operations <;> cases b : p.directedFrom <;>
    simp [paidHere,localService,workBase,a,b,or_assoc,iff_comm]

theorem payroll_compensation (xs : List Pay) (v : Factor) :
   some (payrollValues xs)=some v ↔
     v.total=(xs.map Pay.amount).sum ∧
     v.here=((xs.filter fun p => decide (localService p)).map Pay.amount).sum := by
  have same : paidHere=fun p => decide (localService p) := by
    funext p
    have w := (wage_location p _).mp rfl
    rw [Bool.eq_iff_iff]; simpa using w
  cases v; simp [payrollValues,same,eq_comm,and_comm]

def propertySample : Valuations :=
   ⟨[[⟨true,true,⟨0,12000,1000⟩⟩,⟨true,false,⟨175000,0,0⟩⟩],
     [⟨true,true,⟨150000,0,0⟩⟩,⟨true,false,⟨175000,0,0⟩⟩]],12,false⟩

def travels (otherStateBase : Bool) : Pay :=
   ⟨24000,true,true,false,if otherStateBase then .otherWorkedState else .absent,.here,true⟩
end TaxLaw.CompanyGroupLaw
