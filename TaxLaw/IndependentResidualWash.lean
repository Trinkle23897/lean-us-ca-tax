import TaxLaw.CheckFederalWashEvents
import TaxLaw.Options

namespace TaxLaw.IndependentResidualWash
open Lean StatutoryCheck CheckFederalWashEvents
open California (Date)

/-- §860F(d)(2)(A). Other acquisitions require the usual independently
    established identity test. The two residual categories need no common ID. -/
inductive Kind where
  | residualInAnyREMIC
  | comparableInterestInTaxableMortgagePool
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One loss tranche of a §860G(a)(2) residual interest and one direct
    purchase in the taxpayer's taxable account. No other competing matches.
    Per-unit amounts in cents, same units for both interests. -/
structure Facts where
  residualSold : Sale
  purchased : Replacement
  purchasedKind : Kind
  deriving Repr, ToJson, FromJson

structure Report where
  matchedUnits : Nat
  deniedCents : Nat
  lossFreeOf1091Cents : Nat
  basisPerMatchedUnitCents : Option Nat
  oldHoldingDaysPerMatchedUnit : Nat
  deriving Repr, DecidableEq, ToJson

def verify := "Confirm one 2025 REMIC residual sale, distinct direct purchase and per-unit cost"
def verifyDate := "Confirm the six-month boundary in a month with no corresponding day"

def supported (x : Facts) :=
  let s := x.residualSold
  let r := x.purchased
  let spot := match s.side with | .securityOrOption => true | _ => false
  s.valid && spot && s.units > 0 && r.id != s.id && r.date.valid &&
    r.action == .purchase && r.holder == .taxpayer &&
    r.availableUnits > 0 && r.costOfAcquiredPropertyPerUnit.isSome

def same (x : Facts) :=
  x.purchasedKind != .other || x.purchased.issue == x.residualSold.issue ||
    x.purchased.otherSubstantiallyIdenticalIssues.contains x.residualSold.issue

def before (d : Date) := ISO.afterMonths {d with year := d.year-1} 6
def after (d : Date) := ISO.afterMonths d 6

/-- If the target month lacks that day, do not choose between clipping
    to month-end and carrying the overflow into the next month. -/
def uncertain (endpoint day : Date) :=
  let lastDay := day.year == endpoint.year && day.month == endpoint.month &&
    !({day with day := day.day+1} : Date).valid
  let nextMonth := ISO.afterMonths endpoint 1
  let overflow := day.year == nextMonth.year && day.month == nextMonth.month && day.day ≤ 3
  !endpoint.valid && (lastDay || overflow)

def needsDate (s r : Date) := uncertain (before s) r || uncertain (after s) r
def inSixMonths (s r : Date) :=
  (before s).stamp ≤ r.stamp && r.stamp ≤ (after s).stamp

/-- §1223(3) transfers the old holding period for each matched unit.
    Keep this interval separate from the new one, which can overlap. -/
def run (x : Facts) : Outcome Report :=
  let s := x.residualSold
  let r := x.purchased
  let free := Outcome.ordinary (Report.mk 0 0 (s.units * loss s) none 0)
  if !supported x then .needs verify
  else if loss s == 0 then .outside
  else if (s.dealer && s.ordinaryCourse) || !same x then free
  else if needsDate s.closed r.date then .needs verifyDate
  else if inSixMonths s.closed r.date then
    let n := min s.units r.availableUnits
    .special ⟨n,n*loss s,(s.units-n)*loss s,newBasis s r,civilDay s.closed - civilDay s.acquired⟩
  else free

def predict (x : Facts) : Outcome Report :=
  let s := x.residualSold
  let r := x.purchased
  let all := s.units * (s.adjustedBasisPerUnit - s.proceedsPerUnit)
  let free := Outcome.ordinary (Report.mk 0 0 all none 0)
  if supported x then
    if s.adjustedBasisPerUnit ≤ s.proceedsPerUnit then .outside
    else if !same x || (s.ordinaryCourse && s.dealer) then free
    else if needsDate s.closed r.date then .needs verifyDate
    else if r.date.stamp < (before s.closed).stamp ∨ (after s.closed).stamp < r.date.stamp then free
    else
      let left := s.units - r.availableUnits
      let remaining := left * (s.adjustedBasisPerUnit - s.proceedsPerUnit)
      .special ⟨s.units-left,all-remaining,remaining,prescribedBasis s r,
        civilDay s.closed - civilDay s.acquired⟩
  else .needs verify

theorem full_result (x : Facts) : run x = predict x := by
  let s := x.residualSold
  let r := x.purchased
  have denied : min s.units r.availableUnits * loss s =
      s.units * loss s - (s.units-r.availableUnits) * loss s := by
    rw [← Nat.sub_mul]
    congr 1
    omega
  have hmin : s.units - min s.units r.availableUnits = s.units-r.availableUnits := by omega
  have hleft : s.units - (s.units-r.availableUnits) = min s.units r.availableUnits := by omega
  have noLoss : loss s = 0 ↔ s.adjustedBasisPerUnit ≤ s.proceedsPerUnit := Nat.sub_eq_zero_iff_le
  simp only [s,r,loss] at denied hmin hleft noLoss
  simp only [run,predict,loss,beq_iff_eq,noLoss,hmin,hleft,denied,inSixMonths,
    Bool.and_eq_true,Bool.or_eq_true]
  have basis := transfer_basis x.residualSold x.purchased
  grind

def law (x : Facts) (y : Outcome Report) := y = predict x
theorem agrees (x : Facts) (y : Outcome Report) : run x = y ↔ law x y := by
  rw [full_result]
  exact eq_comm

def july : Facts :=
  ⟨⟨1,21,⟨2024,7,15⟩,⟨2025,7,15⟩,none,.securityOrOption,false,false,3000,2000,10⟩,
   ⟨2,⟨2026,1,15⟩,.purchase,.taxpayer,false,22,[],4,some 2500⟩,
   .residualInAnyREMIC⟩

def wash := rule law run agrees july
theorem all_pairs (x : Facts) : wash.run x = predict x := full_result x

theorem six_month_edges :
    let dated := fun d => {july with purchased := {july.purchased with date := d}}
    let matched := Outcome.special (Report.mk 4 4000 6000 (some 3500) 365)
    let free := Outcome.ordinary (Report.mk 0 0 10000 none 0)
    run july = matched ∧
    run {july with purchasedKind := .comparableInterestInTaxableMortgagePool} = matched ∧
    run {july with purchasedKind := .other} = free ∧
    run (dated ⟨2025,1,15⟩) = matched ∧
    run (dated ⟨2025,1,14⟩) = free ∧
    run (dated ⟨2026,1,16⟩) = free ∧
    inWindow july.residualSold.closed july.purchased.date = false := by decide +kernel

theorem dealer_and_calendar :
    let f := {july with
      residualSold := {july.residualSold with closed := ⟨2025,8,31⟩}
      purchased := {july.purchased with date := ⟨2026,2,28⟩}}
    run f = .needs verifyDate ∧
    run {f with purchased := {f.purchased with date := ⟨2026,3,1⟩}} = .needs verifyDate ∧
    run {july with residualSold := {july.residualSold with proceedsPerUnit := 3000}} = .outside ∧
    run {f with residualSold := {f.residualSold with dealer := true, ordinaryCourse := true}} =
      .ordinary ⟨0,0,10000,none,0⟩ ∧
    run {july with residualSold := {july.residualSold with dealer := true}} =
      .special ⟨4,4000,6000,some 3500,365⟩ := by decide +kernel

end TaxLaw.IndependentResidualWash
