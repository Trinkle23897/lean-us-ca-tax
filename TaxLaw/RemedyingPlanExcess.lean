import TaxLaw.DisposalsByWorkers
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (Testing)
open California (Date)

inductive ExcessPlan where
  | trust401exempt | annuity403a | contract403b | sep408k | exempt501c18
  | secretaryPreviouslyDetermined | other
  deriving DecidableEq, Repr, ToJson, FromJson

/-- One plan, one correction event. Values of both excesses are final
    after QNEC/QMAC and any permissible recharacterization. The
    amount remedied is principal, with the income/forfeitability
    condition already met. No §7503, disaster or other extension. -/
structure CurePlan where
  plan : ExcessPlan
  correction : Testing
  forfeiture : Bool
  deriving Repr, ToJson, FromJson

def runningPlan (x : CurePlan) :=
  let d := x.correction
  d.yearEndCalendarAllExcessAndTimelinessEstablished && d.day.valid && d.day.year ≥ 2025 &&
    (d.eligibleAutomaticExtension || d.day.stamp != 20260316) &&
    d.distributedWithEarningsOrForfeited ≤ d.excess+d.excessAggregate

def correctedPlan (x : CurePlan) : Option (Nat × Nat × Option Nat) :=
  if x.plan == .other then some (0,0,none) else
  if runningPlan x then
    let f := EmployeePlan.failures x.correction
    some (f.excessRemedied,f.federalEmployerChargeCents,
       if x.forfeiture || f.excessRemedied == 0 then none else some x.correction.day.year)
  else none

def RemedyInTime (d : Testing) :=
  d.day.stamp ≤ 20260315 ∨ (d.eligibleAutomaticExtension ∧ d.day.stamp ≤ 20260630)

def ExcessAndRecipient (x : CurePlan) (v : Nat × Nat × Option Nat) :=
  let d := x.correction
  (x.plan=.other ∧ v=(0,0,none)) ∨
  (x.plan≠.other ∧ runningPlan x ∧
    (RemedyInTime d → v.1=d.distributedWithEarningsOrForfeited) ∧
    (¬RemedyInTime d → v.1=0) ∧
    v.2.1 + 10*v.1=10*d.excess+10*d.excessAggregate ∧
    ((x.forfeiture ∨ v.1=0) → v.2.2=none) ∧
    (¬x.forfeiture → v.1>0 → v.2.2=some d.day.year))

theorem employer_and_recipient_years (x : CurePlan) (v : Nat × Nat × Option Nat) :
    correctedPlan x=some v ↔ ExcessAndRecipient x v := by
  by_cases ok : runningPlan x
  · have limit : x.correction.distributedWithEarningsOrForfeited ≤
                 x.correction.excess+x.correction.excessAggregate := by
        simp [runningPlan] at ok
        grind
    obtain ⟨a,t,y⟩ := v
    have s : (Date.mk 2026 3 15).stamp=20260315 := rfl
    have e : (Date.mk 2026 6 30).stamp=20260630 := rfl
    by_cases k:x.plan=ExcessPlan.other
    · simp [correctedPlan,ExcessAndRecipient,k];grind
    cases h:x.correction.eligibleAutomaticExtension <;>
      simp [correctedPlan,ExcessAndRecipient,k,ok,EmployeePlan.failures,RemedyInTime,h,
        Nat.min_eq_right limit,s,e] <;> split <;> grind
  · simp [correctedPlan,ExcessAndRecipient,ok];grind
end TaxLaw.RetirementLaw
