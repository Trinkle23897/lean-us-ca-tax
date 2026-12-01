import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalMinimumCredits

namespace TaxLaw.CheckFederalMinimumScope
open Lean StatutoryCheck

open California (Date)

inductive Company where
  | domestic | foreign | sCorporation | regulatedFund | realEstateFund
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Method where
  | statutory | interim202527 | simplifiedProposed
  deriving Repr, DecidableEq, ToJson, FromJson

-- Extraordinary items under proposed §1.59-2(d)(2)(ii) enter the
-- annualized amounts only once. The two totals include these items.
structure TestYear where
  months : Nat
  afsi : Int
  includingForeignParentedGroup : Int
  extraordinaryAFSI : Int := 0
  extraordinaryWorld : Int := 0
  deriving Repr, ToJson, FromJson

-- A window ends with one prior test year. Use all three years or,
-- for a new company, every tax year since formation, including
-- predecessors. Each method has a different AFSI reconciliation.
structure Window where
  firstDayOfTestYear : Date
  lastDayOfTestYear : Date
  method : Method
  foreignParentedGroup59k2 : Bool
  years : List TestYear
  deriving Repr, ToJson, FromJson

inductive SecretaryRelease where
  | ownershipChange (effectiveFrom : Date)
  | prescribedYearsBelowThreshold (effectiveFrom : Date)
  deriving Repr, ToJson, FromJson

def firstEffective : SecretaryRelease → Date
  | .ownershipChange d | .prescribedYearsBelowThreshold d => d

structure Scope where
  company : Company
  opening : Date
  release : Option SecretaryRelease
  priorWindows : Option (List Window)
  deriving Repr, ToJson, FromJson

def annualize (months : Nat) (total extraordinary : Int) :=
  (total-extraordinary)*(Corp.scale months : Int)+27720*extraordinary

theorem one_time_item (m : Nat) (total extra : Int) (lo : 0 < m) (hi : m ≤ 12) :
    annualize m total extra * m = 27720*((total-extra)*12 + extra*m) := by
  have h := Corp.exact_annualization m lo hi
  have k : (Corp.scale m : Int)*(m : Int) = 27720*12 := by
    simpa using congrArg Int.ofNat h
  unfold annualize
  grind

def groupSum (w : Window) (world : Bool) :=
  (w.years.map fun a =>
    if world then annualize a.months a.includingForeignParentedGroup a.extraordinaryWorld
    else annualize a.months a.afsi a.extraordinaryAFSI).sum

def scale (w : Window) : Int := w.years.length * 27720

def amountTest (w : Window) :=
  let all := groupSum w true
  let home := groupSum w false
  let count := scale w
  let foreign := w.foreignParentedGroup59k2
  match w.method with
  | .statutory => Corp.threshold foreign all home count
  | .interim202527 => Corp.threshold foreign (5*all) (5*home) (4*count)
  | .simplifiedProposed => Corp.threshold foreign (2*all) (2*home) count

def crosses (w : Window) : Prop :=
  let limits : Int × Int := match w.method with
    | .statutory => (1000000000,100000000)
    | .interim202527 => (800000000,80000000)
    | .simplifiedProposed => (500000000,50000000)
  0 < scale w ∧
    (if w.foreignParentedGroup59k2 then
       limits.1*scale w < groupSum w true ∧ limits.2*scale w ≤ groupSum w false
     else limits.1*scale w < groupSum w false)

theorem annual_tests (w : Window) : amountTest w = true ↔ crosses w := by
  cases m : w.method <;> cases f : w.foreignParentedGroup59k2 <;>
    simp [amountTest,crosses,Corp.threshold,m,f] <;> omega

def datesOK (w : Window) :=
  w.firstDayOfTestYear.valid && w.lastDayOfTestYear.valid &&
    w.firstDayOfTestYear.stamp ≤ w.lastDayOfTestYear.stamp

def usable (w : Window) :=
  !w.years.isEmpty && w.years.length ≤ 3 && w.years.all (fun a => 0 < a.months && a.months ≤ 12)

def relevant (q : Scope) (w : Window) :=
  20211231 < w.lastDayOfTestYear.stamp && w.lastDayOfTestYear.stamp < q.opening.stamp &&
    q.release.all (fun r => (firstEffective r).stamp < w.firstDayOfTestYear.stamp)

-- Exceeding a simplified threshold calls for the full test.
-- A previous full-test inclusion independently establishes status.
def result (q : Scope) (w : Window) : Option Bool :=
  if !datesOK w then none
  else if !relevant q w then some false
  else if !usable w then none
  else if !amountTest w then some false
  else if w.method == .statutory then some true else none

def affirmative (q : Scope) (w : Window) : Prop :=
  datesOK w ∧ relevant q w ∧ usable w ∧ w.method = .statutory ∧ crosses w

def negative (q : Scope) (w : Window) : Prop :=
  datesOK w ∧ (¬relevant q w ∨ (usable w ∧ ¬crosses w))

theorem status_test (q : Scope) (w : Window) :
    (result q w = some true ↔ affirmative q w) ∧ (result q w = some false ↔ negative q w) := by
  simp only [result,affirmative,negative,← annual_tests]
  grind

def active (c : Company) := c == .domestic || c == .foreign

def ready (q : Scope) :=
  q.opening.valid && q.opening.year == 2025 && q.release.all
    (fun r => (firstEffective r).valid && (firstEffective r).stamp ≤ q.opening.stamp)

def decideScope (q : Scope) : Option Bool :=
  if !active q.company then some false
  else if !ready q then none
  else q.priorWindows.bind fun rows =>
    if rows.any (fun w => result q w == some true) then some true
    else if rows.all (fun w => result q w == some false) then some false else none

noncomputable def scopeDue (q : Scope) : Option Bool := by
  classical
  exact if q.company ∈ [Company.sCorporation,.regulatedFund,.realEstateFund] then some false
    else if ready q then q.priorWindows.bind fun rows =>
      if ∃ w ∈ rows, affirmative q w then some true
      else if ∀ w ∈ rows, negative q w then some false else none
    else none

theorem whole_lookback (q : Scope) : decideScope q = scopeDue q := by
  have covered : active q.company = false ↔
      q.company ∈ [Company.sCorporation,.regulatedFund,.realEstateFund] := by
    cases q.company <;> decide
  unfold decideScope scopeDue
  simp only [Bool.not_eq_true',covered]
  by_cases c : q.company ∈ [Company.sCorporation,.regulatedFund,.realEstateFund]
  · simp [c]
  · by_cases v : ready q
    · cases q.priorWindows with
      | none => simp [c,v]
      | some rows =>
        classical
        simp [c,v,status_test]
    · simp [c,v]

def test (domestic : Int) : Window :=
  ⟨⟨2024,7,1⟩,⟨2024,12,31⟩,.statutory,true,[⟨6,domestic,550000000,0,0⟩]⟩

def formed (home : Int) : Scope := ⟨.domestic,⟨2025,1,1⟩,none,some [test home]⟩

theorem foreign_floor_and_safe_harbor :
    decideScope (formed 49999999) = some false ∧ decideScope (formed 50000000) = some true ∧
    decideScope {(formed 50000000) with
      priorWindows := some [{(test 50000000) with method := .interim202527}]} = none ∧
    decideScope {(formed 50000000) with
      priorWindows := some [{(test 50000000) with years := [⟨6,50000000,550000000,0,100000000⟩]}]} = some false ∧
    decideScope {(formed 50000000) with release := some (.ownershipChange ⟨2025,1,1⟩)} =
      some false ∧ decideScope {(formed 50000000) with
        company := .realEstateFund
        priorWindows := none} = some false := by decide +kernel

end TaxLaw.CheckFederalMinimumScope
