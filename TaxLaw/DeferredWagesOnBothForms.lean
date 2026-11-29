import TaxLaw.RateOnDeferredPay
namespace TaxLaw.RetirementLaw
open Lean
open Remuneration (Deferred Result Effect)

structure Return409 where
  incomeBeforePlan : Personal.Input
  arrangement : BrokenPlan
  payrollVerifiedAndNoAmountEnteredTwice : Bool
  deriving Repr, ToJson, FromJson

def employeeCase (x : Return409) (r : Deferred) : Remuneration.Case :=
  ⟨x.incomeBeforePlan,.deferred r,x.payrollVerifiedAndNoAmountEnteredTwice⟩

def deferredReturn (x : Return409) : Except String Result :=
  match planDue x.arrangement with
  | none => .error "Verify the plan terms, timing, amounts and interest attributable to this participant."
  | some r => Remuneration.calculate (employeeCase x r)

def incomeIncluding (x : Personal.Input) (e : Effect) :=
  let h := x.base.household
  {x with base := {x.base with
    household := {h with wages := h.wages + e.wageAddition},
    california := {x.base.california with otherTax63 := e.caAdditional}}}

def ReturnPosting (x : Return409) (v : Result) :=
  x.payrollVerifiedAndNoAmountEnteredTwice ∧
  RateApplied false x.arrangement (v.event.wageAddition,v.event.fedAdditional) ∧
  RateApplied true x.arrangement (v.event.wageAddition,v.event.caAdditional) ∧
  v.owner.netTax = v.owner.federal.line.netTax + v.owner.california.netTax ∧
  ∃ t, Personal.calculate (incomeIncluding x.incomeBeforePlan v.event) = .ok t ∧
         v.owner = Remuneration.schedule2 t v.event.fedAdditional

theorem unlessError {α : Type} (test : Bool) (message : String) (amount : Except String α) {v : α}
    (h : (if test then Except.error message else amount) = .ok v) :
    ¬test ∧ amount = .ok v := by cases test <;> simp_all

theorem fromStep {α β : Type} (first : Except String α) (next : α → Except String β) {v : β}
    (h : first.bind next = .ok v) : ∃ a, first = .ok a ∧ next a = .ok v := by
  cases first with
  | error _ => cases h
  | ok a => exact ⟨a,rfl,h⟩

theorem wage_in_both_additions_separate (p : Return409) (v : Result) (h : deferredReturn p = .ok v) :
    ReturnPosting p v := by
  cases a : planDue p.arrangement with
  | none => simp [deferredReturn,a] at h
  | some r =>
    simp only [deferredReturn,a,Remuneration.calculate,employeeCase] at h
    obtain ⟨pass,step⟩ := unlessError _ _ _ h
    have payroll : p.payrollVerifiedAndNoAmountEnteredTwice := by
      simp only [Bool.or_eq_true,Bool.not_eq_true'] at pass
      grind
    obtain ⟨e,posted,next⟩ := fromStep _ _ step
    obtain ⟨t,ok,final⟩ := fromStep _ _ next
    change Personal.calculate (incomeIncluding p.incomeBeforePlan e) = .ok t at ok
    have balance : t.netTax = t.federal.line.netTax + t.california.netTax := by
      obtain ⟨i,_,rfl⟩ := Personal.selected_return _ _ ok
      exact Personal.net_balance _ _
    have total : Result.mk e (Remuneration.schedule2 t e.fedAdditional) = v := Except.ok.inj final
    subst v
    simp only [Remuneration.effect] at posted
    have included := Except.ok.inj (unlessError _ _ _ posted).2
    refine ⟨payroll, (premium_added_to_percentage ..).mp ?_, (premium_added_to_percentage ..).mp ?_,
      (Remuneration.tax_balance _ _ balance).1, t,ok,rfl⟩ <;> simp [amount409,a,←included]

/-- The deferrals in these examples are vested in 2025 and no cash
    distribution has yet occurred. The plan document allows a
    specified employee to take payment starting on the given day. -/
def compensationTerms (day : Nat) : Return409 :=
  ⟨(Remuneration.failedPlan true).income,deferredOfficer day,true⟩
def protectedFunding : Return409 :=
  let p := compensationTerms 15
  let bases : Wages.Earners := ⟨⟨155000,155000⟩,⟨0,0⟩⟩
  {p with arrangement := withAssets,incomeBeforePlan := {p.incomeBeforePlan with wageBases := some bases}}
end TaxLaw.RetirementLaw
