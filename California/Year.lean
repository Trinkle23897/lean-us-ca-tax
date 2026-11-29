import Lean.Data.Json
namespace California
open Lean

/-- A civil date. Tax-year-bound functions in this library require 2025. -/
structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving FromJson, ToJson, Repr, DecidableEq

def Date.stamp (d : Date) := d.year*10000 + d.month*100 + d.day

def Date.valid (d : Date) : Bool :=
  let leap := d.year % 4 == 0 && (d.year % 100 != 0 || d.year % 400 == 0)
  let count := match d.month with
    | 2 => if leap then 29 else 28
    | 4 | 6 | 9 | 11 => 30
    | _ => 31
  d.year > 0 && 1 ≤ d.month && d.month ≤ 12 && 1 ≤ d.day && d.day ≤ count

def Date.valid2025 (d : Date) := d.year == 2025 && d.valid

def Date.quarter (d : Date) := (d.month - 1)/3 + 1

theorem valid_quarter (d : Date) (h : d.valid2025 = true) :
    1 ≤ d.quarter ∧ d.quarter ≤ 4 := by
  simp only [Date.valid2025, Date.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Date.quarter; omega

/-- Rounded amounts in cents. The rate is an integer in millionths so that
    rates such as 3.9375 percent can be represented exactly. -/
def ppm (cents rate : Nat) := (cents * rate + 500000) / 1000000

end California
