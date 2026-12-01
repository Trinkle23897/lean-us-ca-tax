import TaxLaw.CheckAlternatives
import TaxLaw.DeferredPlans
import TaxLaw.PensionEvents
import TaxLaw.Procedure

namespace TaxLaw.CheckFederalCaliforniaSavings
open Lean StatutoryCheck

open California (Date)

/-- One 2025 deferral. Transitional federal relief allows pre-tax age
    catchups where permitted by the plan. Earlier state basis is separate. -/
structure Maximum where
  deferralLimit : Nat
  pretaxExclusion : Nat
  rothContribution : Nat
  deriving Repr, DecidableEq, ToJson

def usable (p : Accounts.Participant457) :=
  Accounts.properPlan p && p.pretax + p.selectedRoth ≤ (Accounts.maximum p).largerLimit

def incomplete : Outcome Maximum :=
  .needs "Check the employer, deferral agreement, eligibility or excess deferrals."

def defer (p : Accounts.Participant457) :=
  if usable p then .ordinary ⟨(Accounts.maximum p).largerLimit,p.pretax,p.selectedRoth⟩
  else incomplete

def BothLimits (p : Accounts.Participant457) (n : Nat) :=
  let special := Accounts.special457 p
  let age := min p.includibleCompensation (Accounts.general457 p + Accounts.ageMore p)
  age ≤ n ∧ special ≤ n ∧ (n = age ∨ n = special)

theorem defer_agrees (p : Accounts.Participant457) (y : Outcome Maximum) :
    defer p = y ↔ ∃ n, BothLimits p n ∧
      ((Accounts.properPlan p ∧ p.pretax + p.selectedRoth ≤ n ∧
        y = .ordinary ⟨n,p.pretax,p.selectedRoth⟩) ∨
       ((¬Accounts.properPlan p ∨ n < p.pretax + p.selectedRoth) ∧ y = incomplete)) := by
  have h : ∀ n, BothLimits p n ↔ n = (Accounts.maximum p).largerLimit := by
    intro n
    simp only [BothLimits,Accounts.maximum]
    omega
  simp [defer, usable, h]
  grind

def saving := rule _ defer defer_agrees (Accounts.planCase 62 7000).plan

/-- A single distribution from an account listed in §17085(b).
    Use state-only basis, excluding all basis already recovered federally. -/
structure Draw where
  date : Date
  federalInclusion : Nat
  remaining17501Through17551 : Nat
  potentialEarlyTax72 : Bool
  simpleParticipation : Option Date
  exceptionAmountAfterBasis : Nat
  deriving Repr, ToJson, FromJson

structure DrawResult where
  allocation : Pension.Recovery
  ratePerThousand : Nat
  additionalTaxMills : Nat
  deriving Repr, ToJson, DecidableEq

def proper (x : Draw) :=
  x.date.valid2025 && (!x.potentialEarlyTax72 ||
    x.simpleParticipation.all (fun d => d.valid && d.stamp ≤ x.date.stamp))

def extraSimple (x : Draw) :=
  x.simpleParticipation.any (fun d => x.date.stamp < (Procedure.months d 24).stamp)

def taxRate (x : Draw) :=
  if !x.potentialEarlyTax72 then 0 else if extraSimple x then 60 else 25

def draw (x : Draw) : DrawResult :=
  let a := Pension.recover x.federalInclusion x.remaining17501Through17551
  let rate := taxRate x
  ⟨a,rate,(a.included - x.exceptionAmountAfterBasis) * rate⟩

def Terms (x : Draw) (r : DrawResult) : Prop :=
  let a := r.allocation
  a.included + a.used = x.federalInclusion ∧ a.balance + a.used = x.remaining17501Through17551 ∧
  (a.included = 0 ∨ a.balance = 0) ∧
  ((¬x.potentialEarlyTax72 ∧ r.ratePerThousand = 0) ∨
   (x.potentialEarlyTax72 ∧ ((extraSimple x ∧ r.ratePerThousand = 60) ∨
    (¬extraSimple x ∧ r.ratePerThousand = 25)))) ∧
  r.additionalTaxMills = (a.included - x.exceptionAmountAfterBasis) * r.ratePerThousand

theorem recoveries (x : Draw) (r : DrawResult) : draw x = r ↔ Terms x r := by
  obtain ⟨⟨a,b,c⟩,s,t⟩ := r
  cases h : x.potentialEarlyTax72 <;> cases t : extraSimple x <;>
    simp [draw, Terms, taxRate, Pension.recover, h, t] <;> grind

def missingDate : Outcome DrawResult := .needs "Verify 2025 receipt and first participation."
def report (x : Draw) := if proper x then .ordinary (draw x) else missingDate

theorem draw_agrees (x : Draw) (y : Outcome DrawResult) :
    report x = y ↔ (proper x ∧ ∃ r, Terms x r ∧ y = .ordinary r) ∨
      (¬proper x ∧ y = missingDate) := by
  by_cases h : proper x <;> simp [report, h, ← recoveries, eq_comm]

def withdrawal (day : Nat) : Draw := ⟨⟨2025,11,day⟩,6300,2100,true,some ⟨2023,11,24⟩,200⟩
def distribution := rule _ report draw_agrees (withdrawal 23)

theorem simple_anniversary :
    report (withdrawal 23) = .ordinary ⟨⟨4200,2100,0⟩,60,240000⟩ ∧
    report (withdrawal 24) = .ordinary ⟨⟨4200,2100,0⟩,25,100000⟩ :=
  by decide +kernel

theorem enhanced_age_and_special_alternatives :
    defer {(Accounts.planCase 63 7000).plan with selectedRoth := 0, pretax := 34750}
      = .ordinary ⟨34750,34750,0⟩ ∧
    defer {(Accounts.planCase 64 7000).plan with selectedRoth := 0, pretax := 34750}
      = incomplete ∧
    defer (Accounts.planCase 64 13000 false).plan = .ordinary ⟨36500,36500,0⟩ :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaSavings
