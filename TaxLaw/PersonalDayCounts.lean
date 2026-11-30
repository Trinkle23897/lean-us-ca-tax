import TaxLaw.MarketEntries
import TaxLaw.AlienPresence

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

open California (Date)
namespace PresenceDefinitions
deriving instance Repr,ToJson,FromJson for Conform.Visitor
end PresenceDefinitions

structure Arrival where
  visitor : Conform.Visitor := .other
  inside : Bool := true
  unableToLeave : Bool := false
  regularCommute : Bool := false
  transit : Bool := false
  crew : Bool := false
  disregardForBoundary : Bool := false
  deriving Repr,ToJson,FromJson

structure Presence2025 where
  jurisdiction : Conform.Territory
  recordDays : List Arrival
  priorResident : Bool := false
  followingResident : Bool := false
  followingPresence : Bool := false
  validElection : Bool := false
  revokedWithConsent : Bool := false
  foreignHomeForRemainder : Bool := false
  lastLPRDay : Option Date := none
  firstPresenceWhileLPR : Option Date := none
  treatyTermination : Bool := false
  consecutiveYears : Nat := 0
  lastPriorYear : Nat := 0
  alternative877 : Nat := 0
  otherwise871 : Nat := 0
  deriving Repr,ToJson,FromJson
def countsPhysical (d : Arrival) :=
  Conform.countDay d.visitor d.inside d.unableToLeave d.regularCommute d.transit d.crew
def countsChoice (d : Arrival) :=
  Conform.countDay d.visitor d.inside false d.regularCommute d.transit d.crew
def countsEdge (d : Arrival) := countsPhysical d && !d.disregardForBoundary
def yearPresence (x : Presence2025) :=
  {x.jurisdiction.days with
    thisYear := (x.recordDays.filter countsPhysical).length, firstYearElectionEffective := false}
def choiceOn (x : Presence2025) :=
  Conform.firstTestingDay (x.recordDays.map countsChoice) x.priorResident
    (Conform.residentInYear (yearPresence x)) x.followingPresence x.validElection x.revokedWithConsent
def dayOfPresence (n : Nat) := California.Statute.plusDays n ⟨2025,1,1⟩
def firstInside (x : Presence2025) :=
  (x.recordDays.findIdx? countsEdge).map dayOfPresence
def lastInside (x : Presence2025) :=
  (x.recordDays.reverse.findIdx? countsEdge).map (fun n => dayOfPresence (364-n))
def presenceStart (x : Presence2025) (a : Conform.Annual) : Option Date :=
  if !Conform.residentInYear a then none else if x.priorResident then some ⟨2025,1,1⟩
  else if Conform.satisfies a then
    (firstInside x).map (fun d =>
      let first := x.firstPresenceWhileLPR.getD d
      if first.stamp < d.stamp then first else d)
  else if a.lawfulPermanentResidentAnyTime then x.firstPresenceWhileLPR
  else (choiceOn x).map (fun n => dayOfPresence (n-1))
def presenceEnd (x : Presence2025) (a : Conform.Annual) : Option Date :=
  if !Conform.residentInYear a then none
  else if !x.foreignHomeForRemainder || x.followingResident || x.followingPresence then some ⟨2025,12,31⟩
  else if a.lawfulPermanentResidentAnyTime then
    x.lastLPRDay.map (fun d =>
      let later := (lastInside x).getD d
      if Conform.satisfies a && later.stamp > d.stamp then later else d)
  else lastInside x
structure AlienYears where
  tests : Conform.ResidenceTests
  first : Option Date
  last : Option Date
  intervening877 : Option Nat
  deriving Repr,DecidableEq,ToJson
def testAlien (x : Presence2025) : Option AlienYears := do
  let a := {yearPresence x with firstYearElectionEffective := (choiceOn x).isSome}
  let dates := x.firstPresenceWhileLPR.toList ++ x.lastLPRDay.toList
  guard (x.recordDays.length == 365 && dates.all (fun d => d.valid && d.year == 2025) &&
    (dates.isEmpty || a.lawfulPermanentResidentAnyTime) &&
    (x.recordDays.filter (·.disregardForBoundary)).length ≤ 10)
  let r ← (Conform.territory {x.jurisdiction with days := a}).toOption
  let start := presenceStart x a
  let stop := presenceEnd x a
  guard (!r.meetsFederalAnnualRule || start.any (fun d => stop.any (fun e => d.stamp ≤ e.stamp)))
  let return877 := r.meetsFederalAnnualRule && x.consecutiveYears ≥ 3 &&
    x.lastPriorYear < 2025 && x.lastPriorYear+3 ≥ 2025 && x.alternative877 > x.otherwise871
  return ⟨r,start,stop,if return877 then some x.alternative877 else none⟩

def immigrationVisit : Presence2025 :=
  {jurisdiction := Conform.visit 138 false false,
    recordDays := List.replicate 60 {inside := false} ++ List.replicate 120 {} ++
      List.replicate 185 {inside := false}}
def visitorClass : Conform.Visitor → Nat
  | .diplomaticInternationalOrImmediateFamily => 0
  | .nonstudentJorQ .. => 1
  | .studentFMJQ .. => 2
  | .athlete .. => 3
  | .other => 4

def residenceDefinitionRows (q : Option Presence2025) : TradeRows :=
  let x := q.getD immigrationVisit
  let r := q.bind testAlien
  let a := yearPresence x
  let yes := r.any (·.tests.meetsFederalAnnualRule)
  let elected := q.bind choiceOn
  let ok (b : Bool) := traceIf (r.isSome && b) "Applicable"
  let day (d : Option Date) := dateIf (r.isSome && d.isSome) (d.getD ⟨2025,1,1⟩)
  let arrivals (accept : Arrival → Bool) := countIf r.isSome (x.recordDays.filter accept).length
  let exempt (i : Nat) := arrivals (fun p => p.inside && Conform.exemptDay p.visitor && visitorClass p.visitor == i)
  let takesChoice := day (elected.map (fun n => dayOfPresence (n-1)))
  let retro := r.bind (·.intervening877)

  List.flatten
    [[[ok yes],
      [ok yes],
      [ok a.lawfulPermanentResidentAnyTime],
      [ok (Conform.satisfies a)],
      [takesChoice],
      [ok (!yes)],
      [day (r.bind (·.first))],
      [day x.firstPresenceWhileLPR],
      [day (if Conform.satisfies a then firstInside x else none)],
      [takesChoice],
      [day (r.bind (·.last))],
      [day (r.bind (·.last))],
      [ok x.foreignHomeForRemainder],
      [ok (!x.followingResident && !x.followingPresence)],
      [arrivals (·.disregardForBoundary)],
      [arrivals (·.disregardForBoundary)],
      [ok (Conform.counted a)],
      [countIf r.isSome a.thisYear],
      [countIf r.isSome (Conform.sixths a)],
      [ok (Conform.closer a)],
      [ok (a.thisYear < 183)],
      [ok a.closerConnectionAndForeignTaxHomeEstablished]],
     List.replicate 3 [ok a.adjustmentPendingOrStepsToPermanentResidence],
     [[arrivals (fun p => p.inside && !countsPhysical p)],
      [arrivals (fun p => p.inside && Conform.exemptDay p.visitor)],
      [arrivals (·.unableToLeave)],
      [ok elected.isSome],
      [ok (!Conform.residentInYear a)],
      [ok (!x.priorResident)],
      [ok x.followingPresence]],
     List.replicate 5 [takesChoice],
     [[arrivals (fun p => p.inside && Conform.exemptDay p.visitor)],
      [ok x.validElection],
      [ok x.revokedWithConsent],
      [arrivals (fun p => p.inside && Conform.exemptDay p.visitor)],
      [arrivals (fun p => p.inside && Conform.exemptDay p.visitor)],
      [exempt 0],
      [exempt 1],
      [exempt 2]],
     List.replicate 4 [exempt 3],
     List.replicate 4 [exempt 0],
     List.replicate 3 [exempt 1],
     List.replicate 5 [exempt 2],
     [[exempt 1],
      [exempt 2]],
     List.replicate 3 [ok a.lawfulPermanentResidentAnyTime],
     [[day (if x.treatyTermination then x.lastLPRDay else none)],
      [arrivals (·.inside)],
      [arrivals (·.inside)],
      [arrivals (·.regularCommute)],
      [arrivals (·.transit)],
      [arrivals (·.crew)],
      [ok x.jurisdiction.countsAndExceptionsConfirmed]],
     List.replicate 5 [checkIf yes "Intersect status dates with taxable year"],
     [[valueIf retro.isSome ((retro.getD 0 : Nat) : Int)],
      [countIf (r.isSome && x.consecutiveYears ≥ 3) x.consecutiveYears],
      [day (r.bind (·.first))],
      [valueIf retro.isSome ((retro.getD 0 : Nat) : Int)],
      [checkIf r.isSome "Review statutory exclusions, treaty and return election"]]]

end TaxLaw.BusinessCreditsLaw
