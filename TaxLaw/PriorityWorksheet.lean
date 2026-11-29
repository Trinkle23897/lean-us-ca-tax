import TaxLaw.PriorityBusiness
namespace TaxLaw.Priority
open Lean
open Quoted

open TaxCode.Individual
structure Deducted where
  yearBegins : Nat
  threshold : Int
  endOfPhaseIn : Int
  columns : List QBI.Component
  businessLossCarried : Nat
  signedActive : Int
  beforeMinimum : Nat
  eligibleForMinimum : Bool
  deduction : Nat
  deriving DecidableEq,ToJson,Repr

def individual (s : Schedule) : Deducted :=
  let all := s.businesses.map (afterService s)
  let cols := portions s
  let before := min (cols.map QBI.Component.eligible).sum
    (QBI.fifth (s.taxableBeforeDeduction - s.positiveNetCapitalIncludingQualifiedDividends))
  let net := activeNet s
  let t := s.year.start s.filing
  ⟨s.year.year,t,t+s.year.band s.filing,cols,QBI.negative all-QBI.positive all,
    net,before,eligibleFloor s.year net,activeDeduction s.year net before⟩

def plausible (s : Schedule) :=
  let keys := s.businesses.map Activity.key
  s.individualCalendarIndependentTradesOnly && s.amountsQbiWagesPropertyAndTimeConfirmed &&
    keys.length == keys.eraseDups.length &&
    s.businesses.all (fun b => b.work.managementMinutes ≤ Passive.combined b.work &&
      b.work.minutes ≤ 365*1440 && b.work.spouse ≤ 365*1440 &&
      b.work.priorIndependentlyMaterialYears.all (fun y => 0 < y && y < s.year.year))

def deduction (s : Schedule) : Except String Deducted :=
  if plausible s then .ok (individual s)
  else .error "Confirm classified independent trades, wages, eligible UBIA and work time for an individual. No prior QBI carry, REIT, PTP, grouping or cooperative."

theorem when_raised (s : Schedule) (v : Deducted) (ok : deduction s = .ok v) :
    plausible s ∧
    (v.deduction > v.beforeMinimum ↔ v.yearBegins = 2026 ∧ v.signedActive ≥ 1000 ∧ v.beforeMinimum < 400) ∧
    (v.deduction ≠ v.beforeMinimum → v.deduction = 400) := by
  unfold deduction at ok
  split at ok <;> try contradiction
  rename_i good
  cases ok
  have q : s.year = .y26 ↔ s.year.year = 2026 := by cases s.year <;> simp [Period.year]
  refine ⟨good,?_⟩
  have := (floor_effect s.year (activeNet s) (individual s).beforeMinimum).2
  rw [q] at this
  exact this

def smallTrade (key : Nat) (q : Int) : Activity :=
  ⟨key,true,false,false,false,q,0,0,0,Passive.work 30001 0⟩
def small (p : Period) (xs : List Activity) : Schedule := ⟨p,.single,40000,0,xs,true,true⟩
def marriedTrade (minutes : Nat) : Schedule :=
  {small .y26 [{smallTrade 1 1000 with work := Passive.work 15000 minutes}] with filing := .mfs}
def pair (n : Nat) := small .y26 [smallTrade 1 1700,smallTrade 2 (-(n:Int))]
def statusEdge (f : Filing) : Schedule :=
  {small .y26 [smallTrade 1 75000] with filing := f, taxableBeforeDeduction := 201775}

set_option maxRecDepth 3600 in
theorem filing_difference :
    (individual (statusEdge .mfs)).deduction = 15000 ∧
    (individual (statusEdge .single)).deduction = 14995 ∧
    (individual (pair 700)).deduction = 400 ∧
    (individual (pair 701)).deduction = 200 := by decide +kernel
end TaxLaw.Priority
