import TaxLaw.DesignatedExpenseCredit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- Segments are disjoint, each with one owner/lessee pool and at most
    one assignee in the assignor's year. Mileage uses thousandths of a mile. -/
structure TrackSegment where
  segment : Nat
  distance : Nat
  classIIOrIIIHolderAtClose : Nat
  holderYearEnd : Date
  assignedTo : Option Nat
  deriving Repr, ToJson, FromJson

structure RailClaim where
  member : Nat
  railroadClassIIOrIII : Bool
  transporterOrSupplierToCoveredRailroad : Bool
  yearStart : Date
  yearEnd : Date
  segments : List TrackSegment
  /-- Gross costs for track held by a covered railroad on January 1, 2015.
      Include roadbed, bridges and structures irrespective of capitalization. -/
  maintenanceOnCoveredTrack : Nat
  /-- Aggregate adjustment to basis references the allowed credit. -/
  creditActuallyAllowedTenths : Option Nat
  disjointGroupAssignmentsAndCostsConfirmed : Bool
  deriving Repr, ToJson, FromJson

def withinRailYear (c : RailClaim) (t : TrackSegment) :=
  c.yearStart.stamp ≤ t.holderYearEnd.stamp && t.holderYearEnd.stamp ≤ c.yearEnd.stamp
def retainedDistance (c : RailClaim) (t : TrackSegment) :=
  if c.railroadClassIIOrIII && t.classIIOrIIIHolderAtClose == c.member &&
    c.yearEnd == t.holderYearEnd && t.assignedTo.isNone then t.distance else 0
def acquiredDistance (c : RailClaim) (t : TrackSegment) :=
  if (c.railroadClassIIOrIII || c.transporterOrSupplierToCoveredRailroad) &&
    t.assignedTo == some c.member && withinRailYear c t then t.distance else 0

theorem assignment_removes_miles (c : RailClaim) (t : TrackSegment) (n : Nat)
    (assignment : t.assignedTo = some n) : retainedDistance c t = 0 := by
  simp [retainedDistance,assignment]

def retainedMiles (c : RailClaim) := (c.segments.map (retainedDistance c)).sum
def incomingMiles (c : RailClaim) := (c.segments.map (acquiredDistance c)).sum
def railLimitTenths (c : RailClaim) := 35 * (retainedMiles c + incomingMiles c)
def trackTenths (c : RailClaim) :=
  min (railLimitTenths c) ((if c.yearStart.year < 2023 then 5 else 4) * c.maintenanceOnCoveredTrack)

def knownRail (c : RailClaim) :=
  c.disjointGroupAssignmentsAndCostsConfirmed && c.yearStart.valid2025 && c.yearEnd.valid &&
    c.yearStart.stamp ≤ c.yearEnd.stamp &&
    decide (c.segments.map (fun t => (t.segment,t.holderYearEnd.stamp))).Nodup &&
    c.segments.all (fun t => t.holderYearEnd.valid && t.assignedTo != some t.classIIOrIIIHolderAtClose)

def railroadRows (c : RailClaim) : CreditRows :=
  let known := knownRail c
  let rail := c.railroadClassIIOrIII
  let assigned := incomingMiles c
  let holder := retainedMiles c
  let ok := known && (rail || (c.transporterOrSupplierToCoveredRailroad && assigned>0))
  let transferred := known && c.segments.any (·.assignedTo.isSome)
  let actually := c.creditActuallyAllowedTenths
  let validBasis := actually.any (· ≤ trackTenths c)
  let distance := fun n => [clause ok False (CreditEffect.count n)]
  [[fractional ok (trackTenths c) 10,
    clause (¬known) False (.review "Validate disjoint assignments, aggregated parties and gross track costs.")],
   [fractional ok (railLimitTenths c) 10],
   [money ok 3500],
   distance (holder+assigned),
   distance holder,
   distance assigned,
   [note transferred "Apply the transfer rules to every assigned track segment."],
   [note transferred "One assignment per assignor tax year, effective at its close."],
   [note transferred "Remove assigned mileage from the holder."],
   [note transferred "Enter assigned mileage in the assignee year containing the effective date."],
   [note ok "Eligible taxpayer."],
   [note (known && rail) "Class II or Class III railroad."],
   [note (known && !rail && c.transporterOrSupplierToCoveredRailroad) "Use assigned mileage only."],
   [money ok c.maintenanceOnCoveredTrack, note ok "Gross maintenance costs on qualifying January 1, 2015 track, including capital costs, ignoring assignor consideration."],
   [note known "Use Surface Transportation Board classification."],
   [note known "Aggregate under rules analogous to §41(f)(1)."],
   [fractional (ok && validBasis) (actually.getD 0) 10,
    clause (ok ∧ ¬validBasis) False (.review "Determine the credit allowed before reducing track basis.")]]

def mileTransfer (toSupplier : Bool) : RailClaim :=
  let endOfYear := Date.mk 2025 12 31
  let track := TrackSegment.mk 1 1250 10 endOfYear (if toSupplier then some 20 else none)
  ⟨10,true,false,⟨2025,1,1⟩,endOfYear,[track],15000,some 0,true⟩

theorem miles_counted_once :
    let claim := mileTransfer true
    knownRail claim ∧ trackTenths claim = 0 ∧
    trackTenths {claim with member := 20, railroadClassIIOrIII := false, transporterOrSupplierToCoveredRailroad := true}
      = 43750 ∧ trackTenths (mileTransfer false) = 43750 := by decide +kernel

inductive SectorExpenses where
  | designatedTesting (facts : TrialYear)
  | trackAssignments (facts : RailClaim)
  deriving Repr, ToJson, FromJson

def sectorPlan : SectorExpenses → Plan CreditEffect
  | .designatedTesting t => ⟨"US:45C",designatedRows t⟩
  | .trackAssignments r => ⟨"US:45G",railroadRows r⟩

abbrev designatedBusinessCostsRule := readPlan sectorPlan
theorem designatedBusinessCosts_cases (k : String) (x : SectorExpenses) (v : Judgments CreditEffect) :
    resolve (designatedBusinessCostsRule k) x = some v ↔ permits (designatedBusinessCostsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
