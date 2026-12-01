import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalRateBands

namespace TaxLaw.CheckFederalAnnualIndex
open Lean StatutoryCheck

open TaxCode.Individual (Filing)

-- September through August. All observations in a given series
-- have the same units. Twelve-month averages cancel in the ratio.
inductive Comparison where
  | chainedAfter2016 (base : List Nat)
  | through2016 (cpiBase cpi2016 chain2016 : List Nat)
  deriving Repr, ToJson, FromJson

def complete (xs : List Nat) := xs.length == 12 && xs.all (· > 0)

def enough : Comparison → Bool
  | .chainedAfter2016 xs => complete xs
  | .through2016 a b c => complete a && complete b && complete c

def relative (latest : List Nat) : Comparison → Nat × Nat
  | .chainedAfter2016 xs => (latest.sum,xs.sum)
  | .through2016 a b c => (latest.sum*b.sum,a.sum*c.sum)

inductive IndexedAmount where
  | ordinaryThreshold (f : Option Filing)
  | capitalThreshold | standardDeduction | personalExemption
  | former68or151Phaseout (f : Filing)
  deriving Repr, ToJson, FromJson

def step : IndexedAmount → Nat
  | .ordinaryThreshold (some .mfs) | .ordinaryThreshold (some .single) | .former68or151Phaseout .mfs => 25
  | _ => 50

structure Facts where
  comparison : Comparison
  chainedSep2023ThroughAug2024 : List Nat
  unadjustedAmount : Nat
  kind : IndexedAmount
  deriving Repr, ToJson, FromJson

structure Result where
  increaseNumerator : Nat
  increaseDenominator : Nat
  roundedIncrease : Nat
  newlyIndexed : Nat
  deriving Repr, DecidableEq, ToJson

def adjust (base increment current old : Nat) : Result :=
  let final := Taxable.indexed base increment current old
  ⟨current-old,old,final-base,final⟩

def statutory (base increment current old : Nat) : Result :=
  let r := current-old
  let raw := r*base/old
  let whole := increment*(raw/increment)
  ⟨r,old,whole,whole+base⟩

theorem round_increase_down (base step now old : Nat) :
    adjust base step now old = statutory base step now old := by
  simp [adjust,statutory,Taxable.indexed,Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.add_comm]

def valid (r : Facts) := enough r.comparison && complete r.chainedSep2023ThroughAug2024

def missing := "Supply all twelve index levels from the appropriate historical BLS vintage"

def run (r : Facts) : Outcome Result :=
  if valid r then
    let a := relative r.chainedSep2023ThroughAug2024 r.comparison
    .ordinary (adjust r.unadjustedAmount (step r.kind) a.1 a.2)
  else .needs missing

def law (r : Facts) (y : Outcome Result) : Prop :=
  let a := relative r.chainedSep2023ThroughAug2024 r.comparison
  (valid r = false ∧ y = .needs missing) ∨
    (valid r = true ∧ y = .ordinary (statutory r.unadjustedAmount (step r.kind) a.1 a.2))

theorem inflation_calculation (r : Facts) (y : Outcome Result) : run r = y ↔ law r y := by
  simp only [run,law,round_increase_down]
  grind

theorem negative_and_partial :
    adjust 1100 50 999 1000 = ⟨0,1000,0,1100⟩ ∧
    adjust 1100 25 1041 1000 = ⟨41,1000,25,1125⟩ := by decide +kernel

end TaxLaw.CheckFederalAnnualIndex
