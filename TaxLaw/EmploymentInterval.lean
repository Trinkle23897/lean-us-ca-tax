import TaxLaw.AbsenceCalendar
namespace TaxLaw.Assess
open Lean
open Residency
inductive Assignment where
  | other
  | employed (job : Absence)
  | accompanying (workerDomiciled : Bool) (job joint : Absence)
  deriving Repr,ToJson,FromJson
def evidence : Assignment → Purpose
  | .other => .ordinary
  | .employed j => .work j.interval
  | .accompanying d i j => .accompany d i.interval j.interval
def coversDays (d : Days) (a : Absence) := completeAbsence a && a.span.includes d
def coversJob (p : Assignment) (d : Days) :=
  valid 2025 (evidence p) && match p with
   | .other => true
   | .employed a => coversDays d a
   | .accompanying _ job other => coversDays other.span job && coversDays d other
def ExemptDays (domiciled : Bool) : Assignment → Prop
   | .other => False
   | .employed a => domiciled ∧ Uninterrupted a
   | .accompanying worker a b => worker ∧ Uninterrupted a ∧ Uninterrupted b
theorem dated_absence (p : Assignment) (d : Days) (ca : Bool) (ok : coversJob p d) :
   safe 2025 ca (evidence p) ↔ ExemptDays ca p := by
  cases p <;> simp_all [coversJob,coversDays,evidence,safe,ExemptDays,←all_calendar_years,usable,and_assoc]

structure Leg where
  days : Days
  place : Location
  domiciled : Bool
  residentAtDeparture : Bool
  temporaryAbsentOrPresentOnAllTheFacts : Option Bool
  applicableUSPostOfSelfOrSpouse : Service
  departure : Assignment
  deriving Repr,ToJson,FromJson
def factsFor (x : Leg) : Facts := ⟨x.place,x.domiciled,x.residentAtDeparture,
    x.temporaryAbsentOrPresentOnAllTheFacts,x.applicableUSPostOfSelfOrSpouse,evidence x.departure⟩
def visitsDuring (j : Absence) := j.allYears.flatMap TaxYear.allReturnVisits
def apart (d v : Days) :=
   civilDay d.last < civilDay v.first || civilDay v.last < civilDay d.first
-- A timeline with a return must be split at its dates, even
-- when the return will be disregarded for the 546-day count.
def coincides (a : Days) (place : Location) (j : Absence) : Bool :=
   match place with
   | .outside => (visitsDuring j).all (apart a)
   | .briefReturnDuringAbsence => (visitsDuring j).any (fun d => d.includes a)
   | .inside => false
theorem physical_return (d : Days) (j : Absence) :
    (coincides d .outside j ↔ ∀ a ∈ visitsDuring j,
       civilDay a.last < civilDay d.first ∨ civilDay d.last < civilDay a.first) ∧
    (coincides d .briefReturnDuringAbsence j ↔ ∃ a ∈ visitsDuring j,
       civilDay a.first ≤ civilDay d.first ∧ civilDay d.last ≤ civilDay a.last) := by
   simp [coincides,Days.includes,apart,or_comm]
def returnMatches (x : Leg) : Bool :=
   match x.departure with
   | .other => x.place != .briefReturnDuringAbsence
   | .employed a | .accompanying _ _ a => coincides x.days x.place a
def legDates (x : Leg) :=
   x.days.valid && x.days.first.year == 2025 && x.days.last.year == 2025 &&
     coversJob x.departure x.days && returnMatches x
def localStatus (x : Leg) : Option Finding :=
   let d := determine 2025 (factsFor x)
   if legDates x && d != .review then some d else none

def workAway (x : Leg) := x.place ≠ .inside ∧ ExemptDays x.domiciled x.departure
def ResidentResult (x : Leg) : Finding → Prop
  | .review => False
  | .nontemporaryHere => x.place = .inside ∧ x.temporaryAbsentOrPresentOnAllTheFacts = some false
  | .safeHarbor => workAway x ∧ ¬ office (factsFor x)
  | .office => office (factsFor x) ∧ ¬workAway x
  | .continues => ¬workAway x ∧ ¬office (factsFor x) ∧ x.place ≠ .inside ∧
       x.temporaryAbsentOrPresentOnAllTheFacts = some true ∧ (x.domiciled ∨ x.residentAtDeparture)
  | .ordinaryNonresident => ¬workAway x ∧ ¬office (factsFor x) ∧
      ((x.place = .inside ∧ x.temporaryAbsentOrPresentOnAllTheFacts = some true ∧ ¬x.residentAtDeparture) ∨
       (x.place ≠ .inside ∧ (x.temporaryAbsentOrPresentOnAllTheFacts = some false ∨
         (x.temporaryAbsentOrPresentOnAllTheFacts = some true ∧ ¬x.domiciled ∧ ¬x.residentAtDeparture))))
theorem branches_of_residence (x : Leg) (r : Finding) :
    localStatus x = some r ↔ legDates x ∧ ResidentResult x r := by
  cases h : legDates x
  · simp [localStatus,h]
  have cover : coversJob x.departure x.days := by simp [legDates] at h;grind
  have a : valid 2025 (factsFor x).absence := by unfold coversJob at cover; simp [factsFor];grind
  have d : harbor 2025 (factsFor x) ↔ workAway x := by
    simp [harbor,factsFor,workAway,dated_absence _ _ _ cover]
  have o : office (factsFor x) → x.place ≠ .inside := by simp [office,factsFor];grind
  have v : workAway x → x.place ≠ .inside := And.left
  simp only [localStatus,h,determine,override,special,a,Bool.not_true,Bool.false_or,Bool.true_and,true_and]
  cases r <;> simp only [ResidentResult,←d] <;> grind [ordinary,factsFor]
end TaxLaw.Assess
