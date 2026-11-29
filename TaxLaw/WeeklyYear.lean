import TaxLaw.AnnualPeriod
namespace TaxLaw.AccountingYear
open Lean
open SourceReading
open California (Date)
open California.Statute (plusDays tomorrow)

/-- The nominal closing month is part of the annual election.
    Weekdays use 0 = Monday through 6 = Sunday. -/
structure Interval where
  first : Date
  last : Date
  deriving ToJson, FromJson, DecidableEq, Repr

def lengthDays (p : Interval) := civilDay p.last + 1 - civilDay p.first

def monthEnd (year month : Nat) : Date :=
  let d := fun n => Date.mk year month n
  if (d 31).valid then d 31 else if (d 30).valid then d 30
  else if (d 29).valid then d 29 else d 28

def weeklyEnd (y m weekday : Nat) (nearest : Bool) : Date :=
  let last := monthEnd y m
  let back := (civilDay last + 7 - weekday) % 7
  if nearest && back ≥ 4 then plusDays (7-back) last
  else {last with day := last.day-back}

structure Weeks where
  month : Nat
  weekday : Nat
  nearest : Bool
  nominalClosingYear : Nat
  regularBasisAndValidElection : Bool
  deriving FromJson, ToJson, Repr

def nominal (w : Weeks) : Interval :=
  ⟨tomorrow (monthEnd (w.nominalClosingYear-1) w.month), monthEnd w.nominalClosingYear w.month⟩

def actual (w : Weeks) : Interval :=
  let last := fun y => weeklyEnd y w.month w.weekday w.nearest
  ⟨tomorrow (last (w.nominalClosingYear-1)),last w.nominalClosingYear⟩

-- An accepted annual period must contain exactly 52 or 53 full weeks.
def valid (caCompany : Bool) (w : Weeks) :=
  let r := actual w
  w.regularBasisAndValidElection && Accounts.eligibleAnnual (.weeks w.month w.weekday w.nearest)
    && r.first.valid && r.last.valid && civilDay r.last % 7 == w.weekday
    && (lengthDays r == 364 || lengthDays r == 371)
    && r.last.stamp > (if caCompany then 19541231 else 19540816)

theorem same_weekday_full_weeks (w : Weeks) (state : Bool) (v : valid state w) :
    civilDay (actual w).last % 7 = w.weekday ∧
    (lengthDays (actual w) = 52*7 ∨ lengthDays (actual w) = 53*7) := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true,beq_iff_eq] at v
  exact ⟨v.1.1.2,v.1.2⟩

-- In a full elected year the two nominal endpoints are within six
-- days of the actual dates. Competing month edges are ≥28 days apart.
def closeTo (a b : Date) := civilDay a ≤ civilDay b+6 && civilDay b ≤ civilDay a+6

theorem nearest_unique (a b c : Date) (h : closeTo a b)
    (differentMonth : civilDay b + 28 ≤ civilDay c ∨ civilDay c + 28 ≤ civilDay b) :
    (civilDay a - civilDay b + (civilDay b - civilDay a)) <
      (civilDay a - civilDay c + (civilDay c - civilDay a)) := by
  simp [closeTo] at h
  omega

inductive Purpose where
  | applicabilityStart | applicabilityEnd | applicabilityIncludes | rate15 | other
  deriving FromJson, ToJson, Repr, DecidableEq

def monthBoundary (d : Date) := d.day == 1 || d == monthEnd d.year d.month

def substitute (caCompany : Bool) (reason : Purpose) (cut : Date) :=
  monthBoundary cut &&
    (reason == .applicabilityStart || reason == .applicabilityEnd ||
      (!caCompany && reason == .applicabilityIncludes))

def coverage (caCompany : Bool) (w : Weeks) (reason : Purpose) (cut : Date) : Option Interval :=
  let p := actual w
  let f := nominal w
  if !valid caCompany w || !cut.valid || !closeTo p.first f.first || !closeTo p.last f.last then none
  else some (if substitute caCompany reason cut then f else p)

theorem no_fiction_for_rates (w : Weeks) (cut : Date) (p : Interval)
    (ok : coverage false w .rate15 cut = some p) : p = actual w := by
  simp [coverage,substitute] at ok
  exact ok.2.symm

theorem company_including (cut : Date) (edge : monthBoundary cut) :
    substitute true .applicabilityIncludes cut = false ∧
    substitute false .applicabilityIncludes cut = true := by simp [substitute,edge]

theorem boundary_only (ca : Bool) (w : Weeks) (reason : Purpose) (d : Date) (p : Interval)
    (ok : coverage ca w reason d = some p) :
    valid ca w = true ∧ closeTo (actual w).first (nominal w).first = true ∧
    closeTo (actual w).last (nominal w).last = true ∧
    (substitute ca reason d = true → p = nominal w) ∧
    (monthBoundary d = false → p = actual w) := by
  simp [coverage,substitute] at *
  grind

structure Reference where
  election : Weeks
  companyCA : Bool
  date : Date
  purpose : Purpose
  deriving FromJson, ToJson, Repr

structure Endpoints where
  actualDays : Nat
  actualInterval : Interval
  intervalForTest : Interval
  nominalMonthUsed : Bool
  beginningOnOrAfter : Bool
  endingAfter : Bool
  includesDay : Bool
  deriving ToJson, Repr, DecidableEq

def dates (r : Reference) : Except String Endpoints := do
  let some p := coverage r.companyCA r.election r.purpose r.date
    | throw "Supply the reference date and an established, regular 52–53 week election"
  let y := actual r.election
  return ⟨lengthDays y, y, p, substitute r.companyCA r.purpose r.date,
    p.first.stamp ≥ r.date.stamp, p.last.stamp > r.date.stamp,
    p.first.stamp ≤ r.date.stamp && r.date.stamp ≤ p.last.stamp⟩

def decemberWeek (reason : Purpose) (ca : Bool := false) (nearest : Bool := false) : Reference :=
  ⟨⟨12,5,nearest,2025,true⟩,ca,⟨2025,1,1⟩,reason⟩

-- Publication 538 illustrates a year starting on Tuesday June 25.
-- The nominal close is June of the following year.
def juneWeek : Reference := ⟨⟨6,0,false,2025,true⟩,false,⟨2024,7,1⟩,.applicabilityStart⟩

theorem weekly_turn :
    (actual juneWeek.election).first = ⟨2024,6,25⟩ ∧
    (nominal juneWeek.election).first = ⟨2024,7,1⟩ ∧
    ((dates juneWeek).toOption.map (·.beginningOnOrAfter)) = some true ∧
    ((dates (decemberWeek .rate15)).toOption.map (·.beginningOnOrAfter)) = some false ∧
    ((dates (decemberWeek .applicabilityStart)).toOption.map (·.beginningOnOrAfter)) = some true := by
  decide +kernel
end TaxLaw.AccountingYear
