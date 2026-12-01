import TaxLaw.CheckCaliforniaParcelDamage
import TaxLaw.HistoricalDisasterRevenue

namespace TaxLaw.CheckCalifornia
open Lean StateProcedureLaw Weather

def listedHazard (a : Aid) (tag : String) (e : HistoricalEpisode) : Prop :=
  match tag with
  | "flooding-rain" => e.mudslides ∧ e.debris ∧ e.damagedWashedOutRoads ∧ e.hazard = .severeRain ∧
      (e.flashFloods ∨ (a.estimateSection = "195.104" ∧ e.flooding))
  | "rain-start" => e.landslides ∧ e.flashFloods ∧ e.debris ∧ e.damagedWashedOutRoads ∧ e.hazard = .severeRain
  | "winter-storm-start" => (e.flooding ∨ e.flashFloods ∨ e.mudslides ∨ e.heavySnowOrSevereRainDamage) ∧
      e.hazard = .winterStorm
  | "proclamation" | "disaster-proclamation" => True
  | "freeze-start" => e.hazard = .freeze
  | "wind-start" => e.hazard = .strongWinds
  | "earthquake" => e.hazard = .quake
  | "wildfire" | "wildfire-start" => e.hazard = .zaca ∨ e.hazard = .wildfire
  | "Zaca-start" => e.hazard = .zaca
  | "explosion-fire" => e.hazard = .explosionAndFire
  | "Oakland-Berkeley" => e.hazard = .oaklandBerkeley
  | "Painted-Cave" => e.hazard = .paintedCave
  | _ => False

theorem primaryHazard_agrees (a : Aid) (tag : String) (e : HistoricalEpisode) :
    hazardInSchedule a tag e = true ↔ listedHazard a tag e := by
  unfold hazardInSchedule listedHazard
  split <;> simp_all <;> grind

inductive RelatedEvent where
  | none | quakeOrAftershockCasualty | stormCasualty | fireCasualty | freezeCasualty
  | fire | fountainFire | riot | mudslideFromOctoberOrNovember2003Fires
  deriving Repr, ToJson, FromJson, DecidableEq

structure DisasterRollGroup extends DisasterRevenueGroup where
  placeWithinCounty : String
  associatedEvent : RelatedEvent
  winter1998to1999 : Bool
  deriving Repr, ToJson, FromJson

def extendedHazard (a : Aid) (g : DisasterRollGroup) (tag : String) : Bool :=
  let e := g.episode
  let v := g.associatedEvent
  let fire := e.hazard == .wildfire || e.hazard == .zaca || v == .fire || v == .fountainFire
  match tag with
  | "quake" => e.hazard == .quake
  | "flood" => e.flooding || e.flashFloods
  | "riot" => v == .riot
  | "fire" => fire
  | "Fountain" => v == .fountainFire
  | "quake-related" => e.hazard == .quake || v == .quakeOrAftershockCasualty
  | "freeze-related-winter" => g.winter1998to1999 && (e.hazard == .freeze || v == .freezeCasualty)
  | "fire-related" => fire || v == .fireCasualty
  | "mudslide-from-fires" => e.mudslides && v == .mudslideFromOctoberOrNovember2003Fires
  | "storm-related" => v == .stormCasualty || e.hazard == .winterStorm || e.hazard == .severeRain ||
      e.flooding || e.flashFloods
  | _ => hazardInSchedule a tag e

def specifiedCause (a : Aid) (tag : String) (g : DisasterRollGroup) : Prop :=
  let e := g.episode
  let v := g.associatedEvent
  let fire := v ∈ [RelatedEvent.fountainFire,.fire] ∨ e.hazard ∈ [HistoricalHazard.zaca,.wildfire]
  match tag with
  | "quake" => e.hazard = .quake
  | "flood" => e.flashFloods ∨ e.flooding
  | "riot" => v = .riot
  | "fire" => fire
  | "Fountain" => v = .fountainFire
  | "quake-related" => v = .quakeOrAftershockCasualty ∨ e.hazard = .quake
  | "freeze-related-winter" => (v = .freezeCasualty ∨ e.hazard = .freeze) ∧ g.winter1998to1999
  | "fire-related" => v = .fireCasualty ∨ fire
  | "mudslide-from-fires" => v = .mudslideFromOctoberOrNovember2003Fires ∧ e.mudslides
  | "storm-related" => e.flooding ∨ e.flashFloods ∨
      e.hazard ∈ [HistoricalHazard.severeRain,.winterStorm] ∨ v = .stormCasualty
  | _ => listedHazard a tag e

theorem hazard_agrees (a : Aid) (g : DisasterRollGroup) (tag : String) :
    extendedHazard a g tag = true ↔ specifiedCause a tag g := by
  simp only [extendedHazard,specifiedCause]
  split <;> simp_all [primaryHazard_agrees] <;> grind

def startsOn : List String :=
  ["rain-start","winter-storm-start","freeze-start","wind-start","wildfire-start","Zaca-start"]

def proclamationWindows : List String := ["proclamation","disaster-proclamation"]

def timelyIncident (w : Window) (e : HistoricalEpisode) : Bool :=
  let start := e.disaster.firstOccurrence.stamp
  let interval :=
    if proclamationWindows.contains w.event then (e.proclamationDate.stamp,e.proclamationDate.stamp)
    else if startsOn.contains w.event then (start,start)
    else (start,e.disaster.lastOccurrence.stamp)
  w.fromStamp ≤ w.toStamp && interval.1 ≤ w.toStamp && w.fromStamp ≤ interval.2

def coveredIncidentDays (w : Window) (e : HistoricalEpisode) : Prop :=
  if w.event ∈ proclamationWindows then
    w.fromStamp ≤ e.proclamationDate.stamp ∧ e.proclamationDate.stamp ≤ w.toStamp
  else if w.event ∈ startsOn then
    w.fromStamp ≤ e.disaster.firstOccurrence.stamp ∧ e.disaster.firstOccurrence.stamp ≤ w.toStamp
  else ∃ d, e.disaster.firstOccurrence.stamp ≤ d ∧ d ≤ e.disaster.lastOccurrence.stamp ∧
    w.fromStamp ≤ d ∧ d ≤ w.toStamp

theorem incidentDays_agree (w : Window) (e : HistoricalEpisode)
    (coherent : e.disaster.firstOccurrence.stamp ≤ e.disaster.lastOccurrence.stamp) :
    timelyIncident w e = true ↔ coveredIncidentDays w e := by
  unfold timelyIncident coveredIncidentDays
  by_cases h : w.event ∈ proclamationWindows
  · simp [h]; omega
  by_cases k : w.event ∈ startsOn
  · simp [h,k]; omega
  simp [h,k]
  constructor
  · intro a
    exact ⟨max w.fromStamp e.disaster.firstOccurrence.stamp, by omega⟩
  · rintro ⟨t,_⟩
    omega

def withinGrant (a : Aid) (county : String) (fy : Nat) (g : DisasterRollGroup) (w : Window) : Bool :=
  let d := g.episode.disaster
  let fillmore := county == "Ventura" && g.placeWithinCounty == "City of Fillmore" &&
    w.places.contains "City of Fillmore"
  declaredCounty false d && d.county == county && fy == w.fiscalStart &&
    (w.places.isEmpty || w.places.contains county || fillmore) && g.episode.proclamationDate.valid &&
    d.firstOccurrence.valid && d.lastOccurrence.valid && d.firstOccurrence.stamp ≤ d.lastOccurrence.stamp &&
    timelyIncident w g.episode && extendedHazard a g w.event

def scheduledCounty (a : Aid) (county : String) (fy : Nat) (g : DisasterRollGroup) (w : Window) : Prop :=
  let e := g.episode
  specifiedCause a w.event g ∧ coveredIncidentDays w e ∧
    e.disaster.lastOccurrence.valid ∧ e.disaster.firstOccurrence.valid ∧ e.proclamationDate.valid ∧
    e.disaster.firstOccurrence.stamp ≤ e.disaster.lastOccurrence.stamp ∧
    w.fiscalStart = fy ∧ county = e.disaster.county ∧ eligibleDistrict false e.disaster ∧
    (w.places = [] ∨ county ∈ w.places ∨
      ("City of Fillmore" ∈ w.places ∧ g.placeWithinCounty = "City of Fillmore" ∧ county = "Ventura"))

theorem withinGrant_agrees (a : Aid) (c : String) (year : Nat) (g : DisasterRollGroup) (w : Window) :
    withinGrant a c year g w = true ↔ scheduledCounty a c year g w := by
  simp [withinGrant,scheduledCounty,declared_agrees,hazard_agrees]
  have hd := incidentDays_agree w g.episode
  grind

end TaxLaw.CheckCalifornia
