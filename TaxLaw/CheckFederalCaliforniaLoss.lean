import TaxLaw.CheckAlternatives
import TaxLaw.PriorBusinessWindows
import TaxLaw.StateSuspensions
import TaxLaw.LocalBusinessLosses

namespace TaxLaw.CheckFederalCaliforniaLoss
open Lean StatutoryCheck

open CarryLaw

/-- Year counts before any extension or election to relinquish the carryback. -/
def periods (origin : Nat) : Outcome (Nat × Nat) :=
  if origin > 2025 then .outside else liftAnswer (since08 origin) .ordinary .outside

def StatutoryPeriods (n : Nat) (v : Nat × Nat) : Prop :=
  n ≥ 2008 ∧ v.2 = 20 ∧
    ((2013 ≤ n ∧ n ≤ 2018 ∧ v.1 = 2) ∨ ((n < 2013 ∨ n > 2018) ∧ v.1 = 0))

theorem periods_agree (n : Nat) (y : Outcome (Nat × Nat)) :
    periods n = y ↔ (n > 2025 ∧ y = .outside) ∨
      (n ≤ 2025 ∧ liftLaw (StatutoryPeriods n) .ordinary .outside y) := by
  by_cases h : n > 2025
  · simp [periods, h, Nat.not_le_of_gt h, eq_comm]
  · simp only [periods, h, ↓reduceIte, false_and, false_or, Nat.le_of_not_gt h, true_and]
    exact lift_agrees _ _ _ _ _ (not_perpetual n)

structure Origin where
  startingYear : Nat
  deriving Repr, ToJson, FromJson

def twenty := rule _ (fun x : Origin => periods x.startingYear)
  (fun x => periods_agree x.startingYear) ⟨2025⟩

/-- WindowCA asks for the base forward period and the cap for a particular
    preceding year, before that year's income limitation. -/
def remaining (x : WindowCA) :=
  x.year ≤ 2025 && x.unused ≤ x.entireLoss

def review : Outcome (Nat × Nat) := .needs "Check the origin and unused balance of this loss."

def cap (x : WindowCA) :=
  if remaining x then Outcome.ordinary (stateLimits x) else review

theorem cap_agrees (x : WindowCA) (y : Outcome (Nat × Nat)) :
    cap x = y ↔ (remaining x ∧ ∃ v, PermittedYears x v ∧ y = .ordinary v) ∨
      (¬remaining x ∧ y = review) := by
  simp only [← not_cares, Option.some.injEq]
  by_cases h : remaining x <;> simp [cap, h, eq_comm]

def ordinaryLoss := rule _ cap cap_agrees ⟨2025,0,false,2023,120000,120000,false⟩

/-- A carry in 2025 can depend on a past denial. Count the extension once
    for the entire suspension, irrespective of the number of denials. -/
def Denial (f : Freeze) (co : Bool) (x : PauseYear) (r : Nat × Nat) : Prop :=
  (Meets f co x ∧ 0 < x.availableWithoutSuspension ∧
      r.1 = x.availableWithoutSuspension ∧ r.2 = extra f x.origin) ∨
  ((¬Meets f co x ∨ x.availableWithoutSuspension = 0) ∧ r = (0,0))

def audit (f : Freeze) (co : Bool) (x : PauseYear) : Outcome (Nat × Nat) :=
  .ordinary (stay f co x)

theorem denial_agrees (f : Freeze) (co : Bool) (x : PauseYear) (y : Outcome (Nat × Nat)) :
    audit f co x = y ↔ ∃ v, Denial f co x v ∧ y = .ordinary v := by
  simp [audit, Denial, ← no_denial_no_extension, eq_comm]

def oldPause (co recession : Bool) :=
  let f := if recession then Freeze.recession else .first
  rule _ (audit f co) (denial_agrees f co) (nearOne (if recession then 2010 else 2003))

def locationGap : Outcome (Nat × Nat) := .needs "Reconcile the regional property and payroll factors."
def area (co farm : Bool) (x : Situs) :=
  inYear x.year (liftAnswer (useHere co farm x) .ordinary locationGap)

theorem area_agrees (co farm : Bool) (x : Situs) (y : Outcome (Nat × Nat)) :
    area co farm x = y ↔
      thisYear x.year (liftLaw (LocalUse co farm x) .ordinary locationGap) y :=
  year_agrees _ _ _ _ (lift_agrees _ _ _ _ _ (continuing_use co farm x))

def localLoss (co farm : Bool) :=
  rule _ (area co farm) (area_agrees co farm) {localFarm co farm with year := 2025}

def elected (co : Bool) (x : SpecialProgram) : Outcome SpecialEffect :=
  .ordinary (localElection co x)

theorem choice_agrees (co : Bool) (x : SpecialProgram) (y : Outcome SpecialEffect) :
    elected co x = y ↔ ∃ r, LocalElection co x r ∧ y = .ordinary r := by
  simp [elected, ← irrevocable_program, eq_comm]

def choice (co : Bool) := rule _ (elected co) (choice_agrees co)
  ⟨false,false,true,false,co,false,false⟩

theorem carryback_ends_after_2018 :
    periods 2018 = .ordinary (2,20) ∧ periods 2019 = .ordinary (0,20) ∧
    cap ⟨2013,0,false,2011,100000,75000,false⟩ = .ordinary (20,50000) :=
  by decide +kernel

theorem income_limit_is_strict :
    let x := nearOne 2010
    audit .recession true x = .ordinary (60000,3) ∧
    audit .recession true {x with incomes.preapportionedAllMembersAfterStateChanges := [180000,119999]}
      = .ordinary (0,0) ∧
    audit .recession true {x with claimYear := 2025} = .ordinary (0,0) :=
  by decide +kernel

/-- RTC §24416.22 prints §22416.7. Even reading it as §24416.7,
    those two origin windows are disjoint. This does not determine
    extensions for an older unused loss. -/
theorem affected_farm_not_twenty (x : Situs) (h : qualifyAtSource true true x) :
    x.source.starts.year + 9 ≤ 2011 ∧ periods x.source.starts.year = .outside := by
  have orig : x.source.area = .affectedFarm ∧ Loss.sourceEligible x.source := by
    simp [qualifyAtSource] at h
    grind
  have year : x.source.starts.year < 2003 := by
    have ok := orig.2
    simp [Loss.sourceEligible,orig.1] at ok
    grind
  have first : ¬2008 ≤ x.source.starts.year := by omega
  have last : ¬x.source.starts.year > 2025 := by omega
  exact ⟨by omega, by simp [periods,since08,first,last,liftAnswer]⟩

theorem old_programs_expire :
    area false true {localFarm false true with year := 2025} = .ordinary (2010,0) ∧
    area true false {localFarm true false with year := 2025} = .ordinary (2011,0) :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaLoss
