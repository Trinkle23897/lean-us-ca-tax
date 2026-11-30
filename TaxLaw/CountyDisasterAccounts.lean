import TaxLaw.QualifiedDisasterDamage
import TaxLaw.HistoricalGrants
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive HistoricalHazard where
  | severeRain | freeze | strongWinds | winterStorm | quake | wildfire
  | zaca | explosionAndFire | oaklandBerkeley | paintedCave | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure HistoricalEpisode where
  disaster : DeclaredDisaster
  proclamationDate : Date
  hazard : HistoricalHazard
  -- The proclamation ties the described storm consequences to the county.
  flooding : Bool
  flashFloods : Bool
  mudslides : Bool
  landslides : Bool
  debris : Bool
  damagedWashedOutRoads : Bool
  heavySnowOrSevereRainDamage : Bool
  deriving Repr, ToJson, FromJson
def hazardInSchedule (a : Weather.Aid) (tag : String) (e : HistoricalEpisode) : Bool :=
  match tag with
  | "flooding-rain" => e.hazard == .severeRain &&
      (if a.estimateSection == "195.104" then e.flooding || e.flashFloods else e.flashFloods) &&
      e.mudslides && e.debris && e.damagedWashedOutRoads
  | "rain-start" => e.hazard == .severeRain && e.flashFloods && e.landslides &&
      e.debris && e.damagedWashedOutRoads
  | "winter-storm-start" => e.hazard == .winterStorm &&
      (e.heavySnowOrSevereRainDamage || e.flooding || e.flashFloods || e.mudslides)
  | "proclamation" | "disaster-proclamation" => true
  | "freeze-start" => e.hazard == .freeze
  | "wind-start" => e.hazard == .strongWinds
  | "earthquake" => e.hazard == .quake
  | "wildfire" | "wildfire-start" => e.hazard == .wildfire || e.hazard == .zaca
  | "Zaca-start" => e.hazard == .zaca
  | "explosion-fire" => e.hazard == .explosionAndFire
  | "Oakland-Berkeley" => e.hazard == .oaklandBerkeley
  | "Painted-Cave" => e.hazard == .paintedCave
  | _ => false
def scheduleDate (stamp : Nat) : Date := ⟨stamp / 10000, stamp / 100 % 100, stamp % 100⟩
def historicalTrigger (w : Weather.Window) (e : HistoricalEpisode) :=
  if w.event == "proclamation" || w.event == "disaster-proclamation" then e.proclamationDate
  else if ["flooding-rain","wildfire","Oakland-Berkeley","Painted-Cave"].contains w.event then
    -- A disaster that began earlier can still occur within the stated range.
    if e.disaster.firstOccurrence.stamp < w.fromStamp && w.fromStamp ≤ e.disaster.lastOccurrence.stamp
    then scheduleDate w.fromStamp else e.disaster.firstOccurrence
  else e.disaster.firstOccurrence
def countyInEvent (a : Weather.Aid) (county : String) (e : HistoricalEpisode) (w : Weather.Window) :=
  let d := e.disaster
  declaredCounty false d && d.county == county && e.proclamationDate.valid &&
    d.firstOccurrence.valid && d.lastOccurrence.valid &&
    d.firstOccurrence.stamp ≤ d.lastOccurrence.stamp &&
    hazardInSchedule a w.event e &&
    Weather.same ⟨w.event,historicalTrigger w e,county,w.fiscalStart,true⟩ w

inductive EducationShare where
  | school (receives42238h onlyBasicConstitutionAid : Bool)
  | countyEducation | communityCollege | other
  deriving DecidableEq, Repr, ToJson, FromJson
def basicStateAidSchool : EducationShare → Bool
  | .school apportioned basicOnly => !apportioned && basicOnly
  | _ => false
inductive DisasterRevenueRoll where
  | regularSecured | supplemental | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure DisasterRevenueEntry where
  property : DisasterParcel
  fiscalStart : Nat
  reassessed170 : Bool
  subdivisionA1 : Bool
  roll : DisasterRevenueRoll
  recipient : EducationShare
  -- Distinct revenue shares lost solely because of reassessment.
  estimatedCents : Nat
  actualCents : Nat
  deriving Repr, ToJson, FromJson
structure DisasterRevenueGroup where
  episode : HistoricalEpisode
  losses : List DisasterRevenueEntry
  deriving Repr, ToJson, FromJson
structure DisasterAccount where
  county : String
  groups : List DisasterRevenueGroup
  controllerAllocatedCents : Nat
  -- Section 196.6 separates the two fires. The prior field covers the
  -- Oakland/Berkeley amount in that section and the total elsewhere.
  separatePaintedCaveAllocationCents : Nat
  deriving Repr, ToJson, FromJson
def schoolRollPosting (s : EducationShare) (cents : Nat) : Weather.Rolls :=
  match s with
  | .school .. => if basicStateAidSchool s then ⟨0,cents,0,0,0⟩ else ⟨0,0,cents,0,0⟩
  | .countyEducation => ⟨0,0,0,cents,0⟩
  | .communityCollege => ⟨0,0,0,0,cents⟩
  | .other => ⟨cents,0,0,0,0⟩
def permissibleRollLoss (a : Weather.Aid) (d : DeclaredDisaster) (actual : Bool)
    (r : DisasterRevenueEntry) :=
  if r.roll == .other || !r.reassessed170 || (!a.collegeExclusion && !r.subdivisionA1) ||
    !qualifiesAsDisasterParcel false d r.property then 0
  else Weather.fundable a (schoolRollPosting r.recipient (if actual then r.actualCents else r.estimatedCents))
def grantMatches (a : Weather.Aid) (tag : Option String) (county : String)
    (g : DisasterRevenueGroup) (w : Weather.Window) :=
  tag.all (· == w.event) && countyInEvent a county g.episode w
def affectedByGrant (a : Weather.Aid) (tag : Option String) (x : DisasterAccount) :=
  x.groups.any (fun g => a.eligible.any (grantMatches a tag x.county g))
-- 'any' prevents counting one loss twice where proclamation windows overlap.
def rollLossForGrant (a : Weather.Aid) (tag : Option String) (x : DisasterAccount)
    (actual : Bool) (overrideYear : Option Nat := none) :=
  (x.groups.map fun g => (g.losses.map fun r =>
    if a.eligible.any (fun w => grantMatches a tag x.county g w && overrideYear.getD w.fiscalStart == r.fiscalStart)
    then permissibleRollLoss a g.episode.disaster actual r else 0).sum).sum
theorem loss_to_excluded_education (a : Weather.Aid) (d : DeclaredDisaster)
    (r : DisasterRevenueEntry) (actual : Bool) :
    permissibleRollLoss a d actual {r with recipient := .countyEducation} = 0 ∧
    permissibleRollLoss a d actual {r with recipient := .school true true} = 0 := by
  simp [permissibleRollLoss,Weather.fundable,schoolRollPosting,basicStateAidSchool]
end TaxLaw.StateProcedureLaw
