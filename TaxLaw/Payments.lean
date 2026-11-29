import TaxLaw.Income

namespace TaxLaw.Payments
open Lean

/-! Ordinary 2025 individual on a calendar year, regular installment method.
    Input amounts are whole dollars. Thresholds are computed in cents.
    Each cumulative required amount is rounded UP to the first sufficient cent.
    Excludes special deadlines, annualization, farmers, fishers, disasters,
    new-law waivers, interest and early final return under §6654(h). -/

inductive Place where | federal | california
  deriving Repr, DecidableEq

structure Four where
  first : Nat
  second : Nat
  third : Nat
  last : Nat
  deriving Repr, ToJson, FromJson, DecidableEq

def Four.sum (q : Four) := q.first + q.second + q.third + q.last

structure Prior where
  yearOfTwelveMonths : Bool
  filed : Bool
  usCitizenOrResidentAllYear : Bool
  /-- Allocated if change in filing status, from 2210 or 5805. -/
  adjustedGrossIncome : Int
  taxAfterCredits : Nat
  withholding : Nat
  deriving Repr, FromJson, ToJson

structure Deposits where
  /-- None means no qualifying prior-year treatment, including exemptions. -/
  prior : Option Prior
  /-- 1040 withholding, or 540 lines 71 and 73. Deemed spread method. -/
  withheld : Nat
  /-- By ordinary due dates, incremental rather than cumulative.
      Includes any 2024 overpayment properly applied to 2025. -/
  timely : Four
  paidAfterLastInstallment : Nat
  deriving Repr, FromJson, ToJson

def small (loc : Place) (separate : Bool) :=
  if loc == .federal then 1000 else if separate then 250 else 500

def exempt (loc : Place) (sep : Bool) (current : Nat) (d : Deposits) :=
  current - d.withheld < small loc sep ||
    d.prior.any (fun p => if loc == .california then
      p.taxAfterCredits - p.withholding < small loc sep
    else p.yearOfTwelveMonths && p.taxAfterCredits == 0 && p.usCitizenOrResidentAllYear)

def priorCents (sep : Bool) (p : Prior) :=
  (if p.adjustedGrossIncome > (if sep then 75000 else 150000) then 110 else 100) *
    p.taxAfterCredits

def safeCents (loc : Place) (sep : Bool) (agi : Int) (current : Nat) (d : Deposits) :=
  let current90 := 90 * current
  if loc == .california && agi ≥ (if sep then 500000 else 1000000) then current90
  else match d.prior with
  | none => current90
  | some p => if p.yearOfTwelveMonths && p.filed then min current90 (priorCents sep p)
    else current90

theorem high_ca (sep : Bool) (agi : Int) (current : Nat) (d : Deposits)
    (h : agi ≥ if sep then 500000 else 1000000) :
    safeCents .california sep agi current d = 90 * current := by simp [safeCents, h]

theorem us_uses_prior (sep : Bool) (agi : Int) (current : Nat) (d : Deposits) (p : Prior)
    (prev : d.prior = some p) (full : p.yearOfTwelveMonths = true) (filed : p.filed = true) :
    safeCents .federal sep agi current d = min (90*current) (priorCents sep p) := by
  simp [safeCents, prev, full, filed]

theorem ca_prior_small (sep : Bool) (c : Nat) (d : Deposits) (p : Prior)
    (prev : d.prior = some p) (low : p.taxAfterCredits - p.withholding < small .california sep) :
    exempt .california sep c d = true := by simp [exempt, prev, low]

def installments (loc : Place) (cents : Nat) : Four :=
  match loc with
  | .federal =>
    let a := (cents + 3)/4
    let b := (cents + 1)/2
    let c := (3*cents + 3)/4
    ⟨a,b-a,c-b,cents-c⟩
  | .california =>
    let a := (3*cents+9)/10
    let b := (7*cents+9)/10
    ⟨a,b-a,0,cents-b⟩

theorem conservation (loc : Place) (n : Nat) : (installments loc n).sum = n := by
  cases loc <;> simp only [installments, Four.sum] <;> omega

theorem ca_third (n : Nat) : (installments .california n).third = 0 := by rfl

def shortfalls (due paid : Four) : Four :=
  let a := (due.first : Int) - 100*paid.first
  let b := a + due.second - 100*paid.second
  let c := b + due.third - 100*paid.third
  let last := c + due.last - 100*paid.last
  ⟨a.toNat,b.toNat,c.toNat,last.toNat⟩

theorem late_does_not_cure (due paid : Four) (n : Nat) :
    (shortfalls due {paid with last := n}).first = (shortfalls due paid).first ∧
    (shortfalls due {paid with last := n}).second = (shortfalls due paid).second ∧
    (shortfalls due {paid with last := n}).third = (shortfalls due paid).third :=
  ⟨rfl, rfl, rfl⟩

structure Settlement where
  penaltyBaseDollars : Nat
  exemptFromInstallments : Bool
  requiredCentsBeforeWithholding : Nat
  neededCentsAfterWithholding : Four
  /-- Snapshots, NOT additive. No interest or penalty amount is assessed. -/
  cumulativeShortfallCents : Four
  paymentsDollars : Nat
  balanceDueDollars : Nat
  refundDollars : Nat
  deriving Repr, ToJson

def settle (loc : Place) (sep : Bool) (agi : Int) (base : Nat) (net : Int)
    (d : Deposits) : Settlement :=
  let waive := exempt loc sep base d
  let required := if waive then 0 else safeCents loc sep agi base d
  let dues := installments loc (required - 100*d.withheld)
  let paid := d.withheld + d.timely.sum + d.paidAfterLastInstallment
  let balance := net - paid
  ⟨base,waive,required,dues,shortfalls dues d.timely,paid,balance.toNat,(-balance).toNat⟩

theorem settlement (loc : Place) (sep : Bool) (agi : Int) (base : Nat) (net : Int) (d : Deposits) :
    let r := settle loc sep agi base net d
    (r.balanceDueDollars : Int) - r.refundDollars + r.paymentsDollars = net ∧
    (r.balanceDueDollars = 0 ∨ r.refundDollars = 0) := by
  simp only [settle]; omega

structure Prepaid where
  federal : Deposits
  california : Deposits
  /-- Part of 540 line 63 ordinary other tax already entered. -/
  state453AInterest : Nat
  deriving Repr, FromJson, ToJson

structure Both where
  federal : Settlement
  california : Settlement
  deriving Repr, ToJson

-- Regular FTB 540-ES calendar. The effective date of an applied
-- prior overpayment must already have been established.
def dated (d : Deposits) (p : SALT.Deposit) : Deposits :=
  let q := d.timely
  if p.on.stamp ≤ 20250415 then {d with timely := {q with first := q.first + p.amount}}
  else if p.on.stamp ≤ 20250616 then {d with timely := {q with second := q.second + p.amount}}
  else if p.on.stamp ≤ 20250915 then {d with timely := {q with third := q.third + p.amount}}
  else if p.on.stamp ≤ 20260115 then {d with timely := {q with last := q.last + p.amount}}
  else {d with paidAfterLastInstallment := d.paidAfterLastInstallment + p.amount}

theorem counted_once (d : Deposits) (p : SALT.Deposit) :
    let s := dated d p
    s.timely.sum + s.paidAfterLastInstallment = d.timely.sum+d.paidAfterLastInstallment+p.amount := by
  unfold dated Four.sum; split <;> grind

def depositsFor (p : Deposits) (li : SALT.Ledger) : Except String Deposits := do
  if p.withheld + p.timely.sum + p.paidAfterLastInstallment ≠ 0 then
    throw "With localTaxes, enter only prior-year facts in payments.california. Current payments come from the dated ledger."
  return (SALT.estimates li).foldl dated {p with withheld := li.caWithholding}

def reconcile (x : Personal.Input) (o : Personal.Output) (p : Prepaid) : Except String Both := do
  let facts := x.base.california
  if facts.residence.source?.isSome || facts.otherTax34 != 0 ||
      p.state453AInterest > facts.otherTax63 then
    throw "Regular resident estimates only, no special distributions, check 453A interest"
  let sep := x.base.household.filing == .mfs
  let f := o.federal.line
  let s := o.california
  let t := s.creditsUsed.left + s.amt + s.behavioralHealthTax + p.state453AInterest
  let state ← match x.localTaxes? with
    | some li => depositsFor p.california li
    | none => pure p.california
  return ⟨settle .federal sep f.agi f.netTax.toNat f.netTax p.federal,
          settle .california sep s.source.agi t.toNat s.netTax state⟩

end TaxLaw.Payments
