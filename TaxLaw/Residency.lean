import California.Sourcing
import TaxLaw.SourceReading

/-! RTC §§17014-17016. A determination concerns a particular interval.
    Domicile, purpose, satisfactory evidence, and whether an office or
    service is within the interval are factual or legal inputs. -/
namespace TaxLaw.Residency
open Lean SourceReading

inductive Service where
  | none | electedUS | legislativeStaffOfUSElected
  | executive (presidential senateConfirmationRequired atPleasure armedForces careerForeignService : Bool)
  deriving Repr, DecidableEq, FromJson, ToJson

def temporaryByOffice : Service → Bool
  | .none => false
  | .executive p s t armed career => p && s && t && !armed && !career
  | _ => true

theorem executive_test (p s t a c : Bool) :
    temporaryByOffice (.executive p s t a c) = true ↔
      p = true ∧ s = true ∧ t = true ∧ a = false ∧ c = false := by
  simp [temporaryByOffice,and_assoc]

-- One row per tax year of the contract. Use an individual's own income
-- from intangible property (cents), without combining two spouses.
structure Annual where
  year : Nat
  returnDays : Nat
  intangibleCents : Int
  deriving Repr, DecidableEq, FromJson, ToJson

structure Interval where
  first : Nat
  last : Nat
  longestUninterruptedDays : Nat
  avoidanceMainPurpose : Bool
  years : List Annual
  deriving Repr, DecidableEq, FromJson, ToJson

def completeInterval (t : Nat) (i : Interval) :=
  i.first ≤ t && t ≤ i.last && i.years.length = i.last - i.first + 1 &&
  i.longestUninterruptedDays ≤ 366*i.years.length &&
  i.years.zipIdx.all (fun (a,k) => a.year = i.first+k && a.returnDays ≤ 366)

-- The supplied run disregards only short returns. If the 45-day
-- threshold is exceeded, no finding on alternate uninterrupted
-- segments is made here. Separate contracts cannot be concatenated.
def within (t : Nat) (i : Interval) :=
  t ≥ 1994 && completeInterval t i && i.longestUninterruptedDays ≥ 546 &&
    !i.avoidanceMainPurpose && i.years.all (fun a => a.returnDays ≤ 45 && a.intangibleCents ≤ 20000000)

theorem every_year (t : Nat) (i : Interval) :
    within t i = true ↔ 1994 ≤ t ∧ completeInterval t i = true ∧
      546 ≤ i.longestUninterruptedDays ∧ i.avoidanceMainPurpose = false ∧
        ∀ a ∈ i.years, a.returnDays ≤ 45 ∧ a.intangibleCents ≤ 20000000 := by
  simp [within,and_assoc]

theorem separate_contracts (t : Nat) (jobs : List Interval)
    (short : ∀ i ∈ jobs, i.longestUninterruptedDays < 546) : jobs.any (within t) = false := by
  cases h : jobs.any (within t)
  · rfl
  · obtain ⟨i,m,k⟩ := List.any_eq_true.mp h
    have := short i m
    have := (every_year _ _).mp k
    omega

inductive Purpose where
  | ordinary
  | work (contract : Interval)
  | accompany (workerDomiciled : Bool) (worker spouse : Interval)
  deriving Repr, DecidableEq, FromJson, ToJson

def valid (t : Nat) : Purpose → Bool
  | .ordinary => true
  | .work i => completeInterval t i
  | .accompany _ i j => completeInterval t i && completeInterval t j &&
    i.first = j.first && i.last = j.last && j.longestUninterruptedDays ≤ i.longestUninterruptedDays

def safe (t : Nat) (domiciled : Bool) : Purpose → Bool
  | .ordinary => false
  | .work i => domiciled && within t i
  | .accompany d i j => d && within t i && within t j

theorem independent_spouse (t : Nat) (d w : Bool) (i j : Interval) :
    safe t d (.accompany w i j) = true ↔
      safe t w (.work i) = true ∧ within t j = true := by simp [safe]

inductive Location where
  | inside | outside | briefReturnDuringAbsence
  deriving Repr, DecidableEq, FromJson, ToJson

structure Facts where
  place : Location
  domiciled : Bool
  residentAtDeparture : Bool
  temporary : Option Bool
  -- Own or spouse's federal post. For the latter the applicable
  -- domiciliary and other factual predicates of (b) must be verified.
  post : Service
  absence : Purpose
  deriving Repr, DecidableEq, FromJson, ToJson

inductive Finding where
  | nontemporaryHere | continues | office | safeHarbor | ordinaryNonresident | review
  deriving Repr, DecidableEq, ToJson

def Finding.resident : Finding → Option Bool
  | .review => none
  | .safeHarbor | .ordinaryNonresident => some false
  | _ => some true

def ordinary (x : Facts) : Finding :=
  match x.temporary with
  | none => .review
  | some p =>
    if x.place = .inside then
      if !p then .nontemporaryHere
      else if x.residentAtDeparture then .review else .ordinaryNonresident
    else if p && (x.domiciled || x.residentAtDeparture) then .continues else .ordinaryNonresident

def office (x : Facts) := x.place != .inside && x.domiciled && temporaryByOffice x.post
def harbor (t : Nat) (x : Facts) := x.place != .inside && safe t x.domiciled x.absence

def special (t : Nat) (x : Facts) : Finding :=
  if !(valid t x.absence) || (harbor t x && office x) then .review
  else if office x then .office else .safeHarbor

def override (t : Nat) (x : Facts) :=
  !valid t x.absence || office x || harbor t x

def determine (t : Nat) (x : Facts) :=
  if override t x then special t x else ordinary x

theorem no_presumed_failure (t : Nat) (x : Facts)
    (a : valid t x.absence = true) (b : office x = false) (c : harbor t x = false) :
    determine t x = ordinary x ∧ (x.temporary = none → determine t x = .review) := by
  simp [determine,override,a,b,c,ordinary]; intro h; simp [h]

theorem continuity (x : Facts) (temp : x.temporary = some true)
    (out : x.place ≠ .inside) (before : x.residentAtDeparture) :
    ordinary x = .continues := by simp [ordinary,temp,out,before]

structure Presumption where
  moreThanNineMonths : Bool
  satisfactoryTemporaryEvidence : Bool
  deriving Repr, DecidableEq, FromJson, ToJson

def presumed (x : Presumption) :=
  California.Sourcing.presumedResident x.moreThanNineMonths x.satisfactoryTemporaryEvidence

theorem rebuttable (x : Presumption) : Rules.Clauses (x.moreThanNineMonths) (x.satisfactoryTemporaryEvidence)
    none (some true) none (presumed x) := by
  unfold Rules.Clauses presumed California.Sourcing.presumedResident
  grind

/-- Conflicting findings and unresolved factual questions go to review.
    An unrebutted presumption alone is recorded separately. -/
def finalStatus (p : Presumption) (x : Facts) : Option Bool :=
  let a := (determine 2025 x).resident
  if a == some false && (presumed p).isSome then none else a

theorem resident_complement (r : Option Bool) :
    California.Sourcing.nonresident r = some true ↔ r = some false := by
  cases r <;> simp [California.Sourcing.nonresident]

def residents : Article "CA:17014" :=
  ⟨checked (fun _ => true) (override 2025) ordinary (special 2025) (determine 2025)
     (fun _ _ => rfl)⟩

def nonresidents : Article "CA:17015" :=
  ⟨direct (fun _ => true) California.Sourcing.nonresident⟩

def presumptions : Article "CA:17016" :=
  ⟨checked (·.moreThanNineMonths) (·.satisfactoryTemporaryEvidence) (fun _ => some true)
    (fun _ => none) presumed (by intro x h; unfold presumed California.Sourcing.presumedResident; grind)⟩

def assignment : Interval :=
  ⟨2024,2026,609,false,[⟨2024,0,0⟩,⟨2025,31,0⟩,⟨2026,0,0⟩]⟩

def boundary (incomeCents : Int) : Interval :=
  { assignment with
    longestUninterruptedDays := 546,
    years := [⟨2024,0,0⟩,⟨2025,45,incomeCents⟩,⟨2026,0,0⟩] }

theorem separate_dollar_limits :
    safe 2025 true (.accompany true (boundary 20000000) (boundary 20000000)) = true ∧
    safe 2025 true (.accompany true (boundary 20000000) (boundary 20000001)) = false ∧
    safe 2025 true (.work (boundary 20000000)) = true := by decide +kernel

end TaxLaw.Residency
