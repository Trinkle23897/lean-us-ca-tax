import TaxLaw.TribalQualification
namespace TaxLaw.Tribal
open Lean
-- Test an entire establishment. Include all outstanding tax-exempt
-- private activity bonds for this establishment, not only this issue.
-- Wages are already §3121(a) wages. Amounts use a common money unit.
inductive Employee where | enrolled | spouseOfEnrolled | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure Wages where
  row : Nat
  paidYear : Nat
  serviceAtEstablishment : Bool
  statusAtIssuer : Employee
  wages3121 : Nat
  deriving Repr,ToJson,FromJson

def counted (year : Nat) (p : Wages) :=
  if p.paidYear+1 == year && p.serviceAtEstablishment && p.statusAtIssuer != .other
  then p.wages3121 else 0

theorem lookback (t : Nat) (p : Wages) (wages : p.wages3121 ≠ 0) :
    counted t p = p.wages3121 ↔
      p.paidYear+1 = t ∧ p.serviceAtEstablishment ∧ p.statusAtIssuer ≠ .other := by
  simp [counted]; grind

structure Face where
  asOfClose : Date
  amount : Nat
  deriving Repr,ToJson,FromJson
structure TestingYear where
  year : Nat
  payroll : List Wages
  amountAtDecember31 : Nat
  replacement90 : Option Face
  establishmentBalancesAndEligiblePayrollComplete : Bool
  deriving Repr,ToJson,FromJson

def wages (y : TestingYear) := (y.payroll.map (counted y.year)).sum
def deadline (y : Nat) := California.Statute.plusDays 90 ⟨y,12,31⟩
def availableAt90 (y : TestingYear) : Option Nat :=
  y.replacement90.bind (fun x => if x.asOfClose = deadline y.year then some x.amount else none)

-- A calendar year starting EXACTLY two years later is excluded.
def first (original : Date) := original.year+3
theorem calendar_testing (d : Date) (t : Nat) (valid : d.valid) :
    first d ≤ t ↔ (California.Date.mk (d.year+2) d.month d.day).stamp < (California.Date.mk t 1 1).stamp := by
  have k : 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ 31 := by
    unfold California.Date.valid at valid
    simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
    grind
  simp only [first,California.Date.stamp]; omega

inductive EndResult where | beforeTest | meets | cured | ceasesAfterDecember31 | review
  deriving Repr,DecidableEq,ToJson

def completeYear (y : TestingYear) :=
  y.establishmentBalancesAndEligiblePayrollComplete && decide (y.payroll.map Wages.row).Nodup

def atMultiple (times : Nat) (y : TestingYear) : EndResult :=
  if y.amountAtDecember31 ≤ times*wages y then .meets else
  match availableAt90 y with
  | none => .review
  | some n => if n ≤ times*wages y then .cured else .ceasesAfterDecember31

def employment (original : Date) (y : TestingYear) :=
  if !original.valid then .review
  else if y.year < first original then .beforeTest
  else if !completeYear y then .review
  else atMultiple 20 y

theorem loses_after_close (d : Date) (y : TestingYear) :
    employment d y = .ceasesAfterDecember31 ↔ d.valid ∧ first d ≤ y.year ∧ completeYear y ∧
      20*wages y < y.amountAtDecember31 ∧
      ∃ x, y.replacement90 = some x ∧ x.asOfClose = deadline y.year ∧ 20*wages y < x.amount := by
  unfold employment atMultiple availableAt90
  cases y.replacement90 <;> simp <;> grind

theorem exactly_90 (d : Date) (y : TestingYear) (v : d.valid) (t : first d ≤ y.year)
    (yes : completeYear y) (excess : 20*wages y < y.amountAtDecember31) (x : Face) :
    employment d {y with replacement90 := some x} = .cured ↔
      x.asOfClose = deadline y.year ∧ x.amount ≤ 20*wages y := by
  have c : completeYear {y with replacement90 := some x} := yes
  have a : wages {y with replacement90 := some x} = wages y := rfl
  simp [employment,v,Nat.not_lt.mpr t,c,atMultiple,availableAt90,a,Nat.not_le.mpr excess]
  grind

theorem extra_day :
    deadline 2023 = ⟨2024,3,30⟩ ∧ deadline 2024 = ⟨2025,3,31⟩ := by decide +kernel
end TaxLaw.Tribal
