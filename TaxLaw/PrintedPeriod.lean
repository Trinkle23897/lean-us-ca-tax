import TaxLaw.WeeklyYear
import California.Reading
import TaxLaw.Time
namespace TaxLaw.Quoted
open Lean
open California (Date)
open California.Statute (dateText)
open AccountingYear (Interval Weeks)

inductive Cycle where
  | taxable | calendar | fiscal | plan | income | tax | assessment | taxablePeriod | reporting
  deriving FromJson, ToJson, Repr, DecidableEq

def Cycle.phrase : Cycle → String
  | .taxable => "taxable year" | .calendar => "calendar year" | .fiscal => "fiscal year"
  | .plan => "plan year" | .income => "income year" | .tax => "tax year"
  | .assessment => "assessment year" | .taxablePeriod => "taxable period"
  | .reporting => "reporting period"

inductive Edge where
  | beginning | commencing | starting | ending
  deriving FromJson, ToJson, Repr, DecidableEq

def Edge.phrase : Edge → String
  | .beginning => "beginning" | .commencing => "commencing"
  | .starting => "starting" | .ending => "ending"

inductive Direction where
  | before | through | onDay | since | after | prior
  deriving FromJson, ToJson, Repr, DecidableEq

def Direction.phrase : Direction → String
  | .before => "before" | .after => "after" | .prior => "prior to"
  | .since => "on or after" | .through => "on or before" | .onDay => "on"

def comparison (kind : Direction) (day cutoff : Nat) : Bool :=
  match kind with
  | .before | .prior => Time.succeeds cutoff day .before
  | .through => Time.succeeds cutoff day .through
  | .since => Time.succeeds cutoff day .from
  | .after => Time.succeeds cutoff day .after
  | .onDay => day == cutoff

def relation (op : Direction) (day cutoff : Nat) : Prop :=
  match op with
  | .before | .prior => day < cutoff | .through => day ≤ cutoff
  | .since => day ≥ cutoff | .after => day > cutoff | .onDay => day = cutoff

theorem comparisons (op : Direction) (d c : Nat) :
    comparison op d c = true ↔ relation op d c := by
  cases op <;> simp [comparison,Time.succeeds,relation]

structure Bound where
  op : Direction
  cut : Date
  deriving FromJson, ToJson, Repr, DecidableEq

def Bound.render (p : Bound) := p.op.phrase ++ " " ++ dateText p.cut

structure Conjunction where
  comma : Bool
  edge : Option Edge
  bound : Bound
  deriving FromJson, ToJson, Repr, DecidableEq

def Conjunction.render (c : Conjunction) :=
  (if c.comma then ", and " else " and ") ++
    (c.edge.map (fun e => e.phrase ++ " ")).getD "" ++ c.bound.render

structure Window where
  cycle : Cycle
  plural : Bool
  verb : Edge
  bound : Bound
  also : Option Conjunction
  deriving FromJson, ToJson, Repr, DecidableEq

def Window.render (w : Window) :=
  w.cycle.phrase ++ (if w.plural then "s " else " ") ++ w.verb.phrase ++ " " ++
    w.bound.render ++ (w.also.map Conjunction.render).getD ""

def Window.tests (w : Window) :=
  (w.verb,w.bound) :: w.also.toList.map (fun c => (c.edge.getD w.verb,c.bound))

/-- Either separately established legal dates of an ordinary period or
    an elected full 52–53 week taxable year for an applicability test.
    An assumed January 1 start must be identified as a hypothetical. -/
inductive Dates where
  | ordinary (cycle : Cycle) (period : Interval)
  | elected (caCompany : Bool) (weeks : Weeks)
  deriving FromJson, ToJson, Repr

def Dates.at (d : Dates) (requested : Cycle) (edge : Edge) (cut : Date) : Option Date := do
  let last := edge == .ending
  let p ← match d with
    | .ordinary k p => if k == requested then some p else none
    | .elected state w =>
      if requested == .taxable then
        AccountingYear.coverage state w (if last then .applicabilityEnd else .applicabilityStart) cut
      else none
  if !cut.valid || !p.first.valid || !p.last.valid || p.last.stamp < p.first.stamp then none
  else some (if last then p.last else p.first)

def testEdge (dates : Dates) (cycle : Cycle) (test : Edge × Bound) :=
  (dates.at cycle test.1 test.2.cut).map fun d =>
    comparison test.2.op d.stamp test.2.cut.stamp

def holds (dates : Dates) (cycle : Cycle) (test : Edge × Bound) : Prop :=
  ∃ d, dates.at cycle test.1 test.2.cut = some d ∧ relation test.2.op d.stamp test.2.cut.stamp

theorem one_cut (q : Dates) (c : Cycle) (t : Edge × Bound) :
    testEdge q c t = some true ↔ holds q c t := by
  simp [testEdge,holds,comparisons]

/-- None if even one required date is unavailable. -/
def Window.test (w : Window) (d : Dates) : Option Bool :=
  let tests := w.tests
  if tests.all (fun t => (testEdge d w.cycle t).isSome)
  then some (tests.all (fun t => testEdge d w.cycle t == some true)) else none

theorem every_cut (w : Window) (d : Dates) :
    w.test d = some true ↔ ∀ t ∈ w.tests, holds d w.cycle t := by
  simp [Window.test,← one_cut]
  grind

theorem missing_cut (w : Window) (d : Dates) :
    w.test d = none ↔ ∃ t ∈ w.tests, testEdge d w.cycle t = none := by
  simp [Window.test]

theorem wrong_period (w : Window) (k : Cycle) (period : Interval) (wrong : k ≠ w.cycle) :
    w.test (.ordinary k period) = none := by
  apply (missing_cut ..).mpr
  exact ⟨(w.verb,w.bound), by simp [Window.tests],by simp [testEdge,Dates.at,wrong]⟩

def calendarDates (kind : Cycle) (year : Nat) :=
  Dates.ordinary kind ⟨⟨year,1,1⟩,⟨year,12,31⟩⟩

def yearsIfCalendar (w : Window) :=
  if w.cycle == .taxable || w.cycle == .calendar then
    [2024,2025,2026].map (fun year => w.test (calendarDates w.cycle year))
  else []
end TaxLaw.Quoted
