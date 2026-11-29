import TaxLaw.LossYears

namespace TaxLaw.Loss
open Lean

/-- The statutory primary cause. A related casualty must be within
    the particular clause (e.g. the specified mudflows in (23)).
    Named incidents are the specific fire or earthquake in the act. -/
inductive Cause where
  | forest | storm | fire | quake | oakland1991 | riots | fountain
  | winter9899Freeze | middleRiverLevee | sanSimeon | wildfire
  | freeze | zaca | wind | tsunami | explosionAndFire
  deriving DecidableEq, Repr, ToJson, FromJson

structure Event where
  eventDate : California.Date -- onset for clauses using "commenced"
  yearSustained : Nat
  cause : Cause
  county : String
  city : String
  inCalifornia : Bool
  /-- Includes identity, direct connection, qualifying severity, and
      any particular named proclamation. Clause (15) means the named
      earthquake and its aftershocks, not a future unrelated quake. -/
  namedEventRelatednessProclamationsVerified : Bool
  governorDisasterArea : Bool
  deriving Repr, ToJson, FromJson

/-- 1–43 in order in §§17207(a),24347.5(a). 44–51 are the
    two earthquakes, the four 2009–10 events, Mendocino and
    San Mateo. 52–54 get a protected NOL, not a 5+10 carry. -/
def listed (corp : Bool) (e : Event) (code : Nat) : Bool :=
  let y := e.eventDate.year
  let m := y*100+e.eventDate.month
  match code with
  | 1 => e.cause == .forest && (y == 1985)
  | 2 => e.cause == .storm && (y == 1986)
  | 3 => e.cause == .forest && (e.yearSustained == 1987)
  | 4 => e.cause == .quake && (y == 1987 && (!corp || m == 198710))
  | 5 => e.cause == .quake && (y == 1989 && (!corp || m == 198910))
  | 6 => e.cause == .fire && (e.yearSustained == 1990)
  | 7 => e.cause == .oakland1991 && (y == 1991)
  | 8 => e.cause == .storm && (m == 199202)
  | 9 => e.cause == .quake && (m == 199204) && e.county == "Humboldt"
  | 10 => e.cause == .riots && (m == 199204 || m == 199205)
  | 11 => e.cause == .quake && (m == 199206 || m == 199207) && e.county == "San Bernardino"
  | 12 => (e.cause == .fire && (m == 199208) && (["Calaveras","Trinity"]).contains e.county) ||
      (e.county == "Shasta" && e.cause == .fountain)
  | 13 => e.cause == .storm && (m == 199301) && (e.city == "Fillmore" || (["Alpine","Contra Costa","Fresno","Humboldt","Imperial",
        "Lassen","Los Angeles","Madera","Mendocino","Modoc","Monterey",
        "Napa","Orange","Plumas","Riverside","San Bernardino","San Diego",
        "Santa Barbara","Sierra","Siskiyou","Sonoma","Tehama","Trinity",
        "Tulare"]).contains e.county)
  | 14 => e.cause == .fire && (m == 199310 || m == 199311) && (["Los Angeles","Orange","Riverside","San Bernardino","San Diego",
        "Ventura"]).contains e.county
  | 15 => e.cause == .quake && (e.eventDate.stamp ≥ 19940117) && (["Los Angeles","Orange","Ventura"]).contains e.county
  | 16 => e.cause == .fire && (m == 199408) && e.county == "San Luis Obispo"
  | 17 => e.cause == .storm && (y == 1995)
  | 18 => e.cause == .storm && (m == 199612 || m == 199701)
  | 19 => e.cause == .storm && (m == 199802)
  | 20 => e.cause == .winter9899Freeze && (y == 1998 || y == 1999)
  | 21 => e.cause == .quake && (m == 200009) && e.county == "Napa"
  | 22 => e.cause == .middleRiverLevee && (m == 200406) && e.county == "San Joaquin"
  | 23 => e.cause == .fire && (m == 200310 || m == 200311) && (["Los Angeles","Riverside","San Bernardino","San Diego",
        "Ventura"]).contains e.county
  | 24 => e.cause == .sanSimeon && (["Santa Barbara","San Luis Obispo"]).contains e.county
  | 25 => e.cause == .wildfire && (e.eventDate.stamp == 20040811) && e.county == "Shasta"
  | 26 => e.cause == .storm && ([200412,200501,200502,200503,200506].contains m) && (["Kern","Los Angeles","Orange","Riverside","San Bernardino",
        "San Diego","Santa Barbara","Ventura"]).contains e.county
  | 27 => e.cause == .storm && ([200512,200601,200603,200604].contains m) && (["Alameda","Alpine","Amador","Butte","Calaveras","Colusa",
        "Contra Costa","Del Norte","El Dorado","Fresno","Humboldt",
        "Kings","Lake","Lassen","Madera","Marin","Mariposa","Mendocino",
        "Merced","Monterey","Napa","Nevada","Placer","Plumas","Sacramento",
        "San Joaquin","San Luis Obispo","San Mateo","Santa Cruz",
        "Shasta","Sierra","Siskiyou","Solano","Sonoma","Stanislaus",
        "Sutter","Trinity","Tulare","Tuolumne","Yolo","Yuba"]).contains e.county
  | 28 => e.cause == .wildfire && (m == 200607) && e.county == "San Bernardino"
  | 29 => e.cause == .wildfire && (y == 2006) && (["Riverside","Ventura"]).contains e.county
  | 30 => e.cause == .freeze && (m == 200701) && (["El Dorado","Fresno","Imperial","Kern","Kings","Madera",
        "Merced","Monterey","Riverside","San Bernardino","San Diego",
        "San Luis Obispo","Santa Barbara","Santa Clara","Stanislaus",
        "Tulare","Ventura","Yuba"]).contains e.county
  | 31 => e.cause == .wildfire && (m == 200706) && e.county == "El Dorado"
  | 32 => e.cause == .zaca && (y == 2007) && (["Santa Barbara","Ventura"]).contains e.county
  | 33 => e.cause == .wildfire && (m == 200707) && e.county == "Inyo"
  | 34 => e.cause == .wildfire && (y == 2007) && (["Los Angeles","Orange","Riverside","San Bernardino","San Diego",
        "Santa Barbara","Ventura"]).contains e.county
  | 35 => e.cause == .wind && (m == 200710) && e.county == "Riverside"
  | 36 => e.cause == .wildfire && (m == 200805 || m == 200806) && (["Butte","Kern","Mariposa","Mendocino","Monterey","Plumas",
        "Santa Clara","Santa Cruz","Shasta","Trinity"]).contains e.county
  | 37 => e.cause == .wildfire && (m == 200807) && e.county == "Santa Barbara"
  | 38 => e.cause == .storm && (m == 200807) && e.county == "Inyo"
  | 39 => e.cause == .wildfire && (m == 200805) && e.county == "Humboldt"
  | 40 => e.cause == .wildfire && (m == 200811) && e.county == "Santa Barbara"
  | 41 => e.cause == .wildfire && (m == 200810 || m == 200811) && (["Los Angeles","Ventura"]).contains e.county
  | 42 => e.cause == .wildfire && (m == 200811) && (["Orange","Riverside","San Bernardino"]).contains e.county
  | 43 => e.cause == .wildfire && (m == 200905) && e.county == "Santa Barbara"
  | 44 => e.cause == .quake && (m == 201001) && e.county == "Humboldt"
  | 45 => e.cause == .quake && (m == 201004) && e.county == "Imperial"
  | 46 => e.cause == .wildfire && (m == 200908) && (["Los Angeles","Monterey"]).contains e.county
  | 47 => e.cause == .wildfire && (m == 200908) && e.county == "Placer"
  | 48 => e.cause == .storm && (m == 201001) && (["Calaveras","Imperial","Los Angeles","Orange","Riverside",
        "San Bernardino","San Francisco","Siskiyou"]).contains e.county
  | 49 => e.cause == .wildfire && (m == 201007) && e.county == "Kern"
  | 50 => e.cause == .tsunami && (m == 201103) && e.county == "Mendocino"
  | 51 => e.cause == .explosionAndFire && (m == 201009) && e.county == "San Mateo"
  | 52 => e.cause == .storm && (m == 201103) && e.county == "Santa Cruz"
  | 53 => e.cause == .wind && (m == 201111) && (["Los Angeles","San Bernardino"]).contains e.county
  | 54 => e.cause == .wildfire && (m == 201405) && e.county == "San Diego"
  | _ => false

def protectedNOL (code : Nat) := 52 ≤ code && code ≤ 54

def qualifies (corp : Bool) (e : Event) (code : Nat) :=
  e.inCalifornia && e.eventDate.valid && e.namedEventRelatednessProclamationsVerified &&
    (e.governorDisasterArea || protectedNOL code) && listed corp e code

theorem october_for_company (e : Event) (oct : e.eventDate.month ≠ 10) :
    listed true e 4 = false ∧ listed true e 5 = false := by
  simp [listed]; grind

theorem external_cause (corp : Bool) (e : Event) (n : Nat)
    (openIssue : !e.inCalifornia || !e.namedEventRelatednessProclamationsVerified) :
    qualifies corp e n = false := by simp [qualifies] at *; grind

end TaxLaw.Loss
