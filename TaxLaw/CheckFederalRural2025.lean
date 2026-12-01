import TaxLaw.CheckAlternatives
import TaxLaw.RemainingPayments
import TaxLaw.SecuredInterest

namespace TaxLaw.CheckFederalRural2025
open Lean StatutoryCheck ReplacementLaw
open Disposition (FarmEvent Payment)

def Schedule (p : Acreage) (v : Option Installments) : Prop :=
  farmData p ∧ (v.isSome ↔ Eleven p) ∧
    (∀ a, v = some a → p.suppliedScheduleAndRestriction ∧
      4*a.eachOfFourCents = 100*NetLiability p ∧ a.firstDue = p.dueUnextended ∧
      a.calendarOfOtherThree = "next three unextended return dates" ∧ a.caAllowsElection = false)

def ask : Outcome (Installments × Payment) :=
  .needs "Check tax periods, Form 1062, Schedule A and the covenant."

def disposition (x : Acreage × FarmEvent) :=
  liftAnswer (payOnTime x.1)
    (fun v => liftAnswer v (fun i => .ordinary (i,Disposition.payment (f1062 x.1) x.2)) .outside) ask

def Sale (x : Acreage × FarmEvent) (y : Outcome (Installments × Payment)) : Prop :=
  (Schedule x.1 none ∧ y = .outside) ∨
    (∃ i e, Schedule x.1 (some i) ∧ DebtTiming x.1 x.2 e ∧ y = .ordinary (i,e)) ∨
    ((∀ v, ¬Schedule x.1 v) ∧ y = ask)

theorem installment_agrees (x : Acreage × FarmEvent) (y : Outcome (Installments × Payment)) :
    disposition x = y ↔ Sale x y := by
  have duty (v) : payOnTime x.1 = some v ↔ Schedule x.1 v := preserves_total_tax _ v
  simp only [Sale, ← duty, ← statutory_payment_event, disposition]
  cases h : payOnTime x.1 with
  | none => simp [liftAnswer, eq_comm]
  | some t => cases t <;> simp [liftAnswer, eq_comm]

def sale := rule _ disposition installment_agrees (fieldSale 5, .normal)

theorem start_and_assumption :
    disposition (fieldSale 4,.normal) = .outside ∧
    disposition (fieldSale 5,.substantialSaleCTrustEstate true true) =
      .ordinary (⟨318750,⟨2026,4,15⟩,"next three unextended return dates",false⟩,.buyerAssumes) :=
  by decide +kernel

open ProtectedLaw Lender

/-- One calendar-year loan at par with an even accrual. Where both
    partial refinancing and partial security apply, require an allocation. -/
def Amount (x : Loan) (v : Allocation) : Prop :=
  (PropertyMatch x ∧ LenderClass x) ∧ x.principal > 0 ∧ x.oldDebtRefinanced ≤ x.principal ∧
    (x.oldDebtRefinanced = 0 ∨ x.oldDebtRefinanced = x.principal ∨ backed x = x.principal) ∧
    v.qualifiedPrincipal = min (x.principal-x.oldDebtRefinanced) (backed x) ∧
    v.excludeNumerator = x.interestReceived*v.qualifiedPrincipal ∧
    v.denominator = x.principal*4 ∧ v.section265PerHundredOnQualified = 25

private def allocationNeeded : Outcome Allocation :=
  .needs "Verify issue date, par principal, and allocation between refinanced and secured portions."

def rural (x : Loan) :=
  if !x.issue.valid || x.issue.year > 2025 then allocationNeeded
  else liftAnswer (percentage139L x) .ordinary (if Lender.applies x then allocationNeeded else .outside)

def Interest (x : Loan) (y : Outcome Allocation) : Prop :=
  if x.issue.valid ∧ x.issue.year ≤ 2025 then
    liftLaw (Amount x) .ordinary (if Lender.applies x then allocationNeeded else .outside) y
  else y = allocationNeeded

theorem receipt_agrees (x : Loan) (y : Outcome Allocation) : rural x = y ↔ Interest x y := by
  have h : ∀ v, percentage139L x = some v ↔ Amount x v := par_amount x
  have agree := lift_agrees (percentage139L x) (Amount x) .ordinary
    (if Lender.applies x then allocationNeeded else .outside) y h
  simp only [Interest,rural,← agree]
  simp
  grind

def security := rule _ rural receipt_agrees (crop 800000 200000).loan

theorem secured_portion :
    rural (crop 800000 200000).loan = .ordinary ⟨800000,19200000000,4000000,25⟩ ∧
    rural (crop 799999 200000).loan = allocationNeeded ∧
    rural {(crop 800000).loan with issue := ⟨2025,7,4⟩} = .outside := by decide +kernel

end TaxLaw.CheckFederalRural2025
