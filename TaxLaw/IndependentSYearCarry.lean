import TaxLaw.CheckFederalCarry
import TaxLaw.CheckWorksheetFirm

namespace TaxLaw.IndependentSYearCarry
open Lean StatutoryCheck Periods SmallFirm

/-- One C-year loss, one continuous calendar-year S election and one conversion
    asset group. Opening balances are after all uses through 2024. Line 16
    amounts include recognized gain brought forward, split by character.
    Whole dollars. No competing losses or NOL on line 19. -/
structure Facts where
  lossYear : Nat
  firstSYear : Nat
  ordinaryLoss : Nat
  foreignTakingLoss : Nat
  capitalGainNetLine16 : Nat
  ordinaryNetLine16 : Int
  taxableLimitLine17 : Nat
  remainingBuiltInGainB8 : Nat
  otherCapitalLossLimit : Option Nat
  allowedCreditLine22 : Nat
  deriving Repr, ToJson, FromJson

def Facts.age (x : Facts) := 2025 - x.lossYear
def Facts.opening (x : Facts) : Tranches := ⟨x.ordinaryLoss,x.foreignTakingLoss⟩
def Facts.line16 (x : Facts) := ((x.capitalGainNetLine16 : Int) + x.ordinaryNetLine16).toNat

def limits (x : Facts) (applied : Nat) : Limit :=
  ⟨⟨x.firstSYear,1,1⟩, ⟨2025,12,31⟩, false, true, x.remainingBuiltInGainB8,
   x.line16, 0, x.taxableLimitLine17, applied, x.allowedCreditLine22⟩

abbrev valid (x : Facts) :=
  2015 ≤ x.lossYear ∧ x.lossYear < x.firstSYear ∧ x.firstSYear ≤ 2025 ∧
    (x.ordinaryLoss = 0 ∨ x.age ≤ 5) ∧ (limits x 0).start.valid = true

structure Report where
  age : Nat
  loss : Next
  scheduleD : Special
  deriving Repr, DecidableEq, ToJson

def reconcile := "Check calendar years and the unexpired opening C-year loss"
def netting := "Confirm how much C-year loss is consumed when ordinary losses offset built-in capital gains"
def apportion := "Resolve the fractional-dollar line 19 allocation under section 1.1374-2(b)"

/-- A negative ordinary component can leave more recognized capital gain
    than line 18. Check the carry consumed separately if that difference
    matters even after applying any outside restriction such as §383. -/
abbrev excessPossible (x : Facts) (n : Nat) :=
  x.ordinaryNetLine16 < 0 ∧ 0 < n ∧ n < x.ordinaryLoss + x.foreignTakingLoss ∧
    (x.otherCapitalLossLimit = none ∨ n < x.otherCapitalLossLimit.getD 0)

/-- §1.1374-2(b) allocates the three-way limit ratably. The line 18
    ceiling here is used only after checking excessPossible. -/
def capacity (x : Facts) (line18 : Nat) : Option Nat :=
  let numerator := min x.capitalGainNetLine16 x.line16 * line18
  let floor := numerator / x.line16
  let cap := min (x.ordinaryLoss + x.foreignTakingLoss) (x.otherCapitalLossLimit.getD line18)
  if x.line16 = 0 ∨ line18 = 0 then some 0
  else if cap ≤ floor then some cap
  else if numerator % x.line16 = 0 then some floor else none

/-- Compare the available loss with the exact fraction by cross multiplication,
    before deciding if a whole-dollar line 19 can be determined. -/
def line19 (x : Facts) (recognized : Nat) : Option Nat :=
  let bound := min (x.ordinaryLoss + x.foreignTakingLoss) (x.otherCapitalLossLimit.getD recognized)
  let product := min x.capitalGainNetLine16 x.line16 * recognized
  if x.line16 = 0 ∨ recognized = 0 then some 0
  else if product < bound * x.line16 then
    if product % x.line16 ≠ 0 then none else some (product / x.line16)
  else some bound

theorem ratable_limit (x : Facts) (n : Nat) : capacity x n = line19 x n := by
  by_cases h : x.line16 = 0
  · simp [capacity,line19,h]
  · have pos : 0 < x.line16 := by omega
    simp only [capacity, line19, h, Nat.le_div_iff_mul_le pos]
    grind

def run (x : Facts) : Outcome Report :=
  if valid x then
    let first := gains false false (limits x 0)
    if excessPossible x first.recognized then .needs netting else
    match capacity x first.recognized with
    | none => .needs apportion
    | some room =>
      let loss := advance x.age x.opening room
      let tax := gains false false (limits x (loss.applied.ordinary + loss.applied.foreign))
      .ordinary ⟨x.age,loss,tax⟩
  else .needs reconcile

/-- Line 18, then the C-year capital loss deduction on line 19, then
    the 21% tax and permitted credits. Every S year consumes one year of
    the five- or ten-year period, including a year with no corporate tax. -/
def predict (x : Facts) : Outcome Report :=
  if valid x then
    let line16 := if AmountRecheck.inWindow false (limits x 0) then x.line16 else 0
    let line18 := min x.remainingBuiltInGainB8 (min x.taxableLimitLine17 line16)
    if excessPossible x line18 then .needs netting else
    match line19 x line18 with
    | none => .needs apportion
    | some room =>
      let loss := CheckFederalCarry.allocation (2024 - x.lossYear) x.opening room
      let deduction := loss.applied.ordinary + loss.applied.foreign
      .ordinary ⟨x.age,loss,AmountRecheck.formD false false (limits x deduction)⟩
  else .needs reconcile

theorem full_return (x : Facts) : run x = predict x := by
  by_cases h : valid x
  · have age : x.age = (2024-x.lossYear)+1 := by
      have := h.2.1
      have := h.2.2.1
      unfold Facts.age
      omega
    have line18 : (gains false false (limits x 0)).recognized =
        min x.remainingBuiltInGainB8 (min x.taxableLimitLine17
          (if AmountRecheck.inWindow false (limits x 0) then x.line16 else 0)) := by
      rw [AmountRecheck.scheduleD _ _ _ h.2.2.2.2]
      simp only [AmountRecheck.formD, limits, Nat.sub_zero]
    simp only [run,predict,ite_eq_left h,← line18,ratable_limit]
    split
    · rfl
    split
    · rfl
    · rename_i room _
      have step : advance x.age x.opening room =
          CheckFederalCarry.allocation (2024-x.lossYear) x.opening room := by
        rw [age, CheckFederalCarry.limited_periods]
      rw [step]
      exact congrArg (fun v => Outcome.ordinary (Report.mk _ _ v))
        (AmountRecheck.scheduleD false false _ h.2.2.2.2)
  · simp [run,predict,h]

def law (x : Facts) (y : Outcome Report) := y = predict x
theorem agrees (x : Facts) (y : Outcome Report) : run x = y ↔ law x y := by
  rw [full_return]
  exact eq_comm

/-- §1.1374-2(e) with the dates moved to 2025 and a $5,000 C-year
    capital loss still available on January 1. -/
def example2025 : Facts := ⟨2020,2021,5000,0,5000,15000,9600,50000,none,0⟩
def carry := rule law run agrees example2025
theorem all_years (x : Facts) : carry.run x = predict x := full_return x

theorem fifth_year_and_proration :
    run example2025 = .ordinary
      ⟨5,⟨⟨2400,0⟩,⟨0,0⟩,⟨2600,0⟩⟩,⟨true,9600,2400,7200,10400,1512⟩⟩ ∧
    run {example2025 with capitalGainNetLine16 := 0, ordinaryNetLine16 := 20000} =
      .ordinary ⟨5,⟨⟨0,0⟩,⟨0,0⟩,⟨5000,0⟩⟩,⟨true,9600,0,9600,10400,2016⟩⟩ ∧
    run {example2025 with firstSYear := 2022, lossYear := 2021, otherCapitalLossLimit := some 1000} =
      .ordinary ⟨4,⟨⟨1000,0⟩,⟨4000,0⟩,⟨0,0⟩⟩,⟨true,9600,1000,8600,10400,1806⟩⟩ :=
  by decide +kernel

theorem elapsed_years :
    run {example2025 with ordinaryLoss := 0, foreignTakingLoss := 5000,
                          firstSYear := 2020, lossYear := 2015} =
      .ordinary ⟨10,⟨⟨0,0⟩,⟨0,0⟩,⟨0,5000⟩⟩,⟨false,0,0,0,0,0⟩⟩ ∧
    run {example2025 with capitalGainNetLine16 := 0, ordinaryNetLine16 := 0} =
      .ordinary ⟨5,⟨⟨0,0⟩,⟨0,0⟩,⟨5000,0⟩⟩,⟨true,0,0,0,0,0⟩⟩ ∧
    run {example2025 with taxableLimitLine17 := 9601} = .needs apportion ∧
    run {example2025 with lossYear := 2019} = .needs reconcile := by decide +kernel

theorem zero_capacity (x : Facts) :
    capacity x 0 = some 0 ∧ line19 x 0 = some 0 ∧ ¬ excessPossible x 0 := by
  simp [capacity,line19,excessPossible]

theorem netting_and_zero :
    let x := {example2025 with ordinaryNetLine16 := -1000}
    run x = .needs netting ∧
    run {x with otherCapitalLossLimit := some 4000} =
      .ordinary ⟨5,⟨⟨4000,0⟩,⟨0,0⟩,⟨1000,0⟩⟩,⟨true,4000,4000,0,0,0⟩⟩ ∧
    run {x with ordinaryNetLine16 := -5000} =
      .ordinary ⟨5,⟨⟨0,0⟩,⟨0,0⟩,⟨5000,0⟩⟩,⟨true,0,0,0,0,0⟩⟩ ∧
    run {x with taxableLimitLine17 := 0} =
      .ordinary ⟨5,⟨⟨0,0⟩,⟨0,0⟩,⟨5000,0⟩⟩,⟨true,0,0,0,4000,0⟩⟩ := by decide +kernel

end TaxLaw.IndependentSYearCarry
