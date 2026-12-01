import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- Day 1 is January 1 of the reporting year 2025. Amounts are cents. -/
structure YearAccount where
  account : Account
  agreementSection : String
  writtenInstallmentAgreement : Bool
  firstEffectiveDay : Int
  firstDayNoLongerEffective : Option Int
  taxpayerEligibilityTestDay : Int
  openingBalance : Int
  paymentEntries : List (Int × Nat)
  netNonpaymentDebitsInYear : Int
  deriving Repr, ToJson, FromJson

structure RequiredAnnualStatement where
  opening : Int
  payments : List (Int × Nat)
  closing : Int
  deriving Repr, DecidableEq, ToJson

def recordedYear : List (Int × Nat) → List (Int × Nat) → Prop
  | [], ps => ps = []
  | e :: es, ps =>
    ((e.1 ≤ 0 ∨ e.1 > 365) ∧ recordedYear es ps) ∨
    (0 < e.1 ∧ e.1 ≤ 365 ∧ ∃ rest, ps = e :: rest ∧ recordedYear es rest)

def yearPayments (entries : List (Int × Nat)) :=
  entries.filter fun e => decide (1 ≤ e.1 ∧ e.1 < 366)

theorem recorded_agrees (entries ps : List (Int × Nat)) :
    yearPayments entries = ps ↔ recordedYear entries ps := by
  induction entries generalizing ps with
  | nil => simp [yearPayments, recordedYear, eq_comm]
  | cons e es ih =>
    rw [recordedYear]
    simp only [← ih]
    by_cases h : 1 ≤ e.1 ∧ e.1 < 366 <;> simp [yearPayments,h] <;> grind

def annualStatementRun (p : Account) (article : String) (x : YearAccount) : Outcome RequiredAnnualStatement :=
  let testDay := x.taxpayerEligibilityTestDay
  let live := x.writtenInstallmentAgreement && x.firstEffectiveDay ≤ testDay &&
    !(x.firstDayNoLongerEffective.any (· ≤ testDay))
  let paid := yearPayments x.paymentEntries
  ordinaryWhen (x.account == p && x.agreementSection == article && testDay ≥ 1 && testDay ≤ 365 && live)
    ⟨x.openingBalance, paid, x.openingBalance + x.netNonpaymentDebitsInYear - (paid.map Prod.snd).sum⟩

def annualStatementLaw (p : Account) (article : String) (x : YearAccount) : Outcome RequiredAnnualStatement → Prop :=
  effectLaw (x.account = p ∧ x.agreementSection = article ∧ x.writtenInstallmentAgreement ∧
    1 ≤ x.taxpayerEligibilityTestDay ∧ x.taxpayerEligibilityTestDay ≤ 365 ∧
    x.firstEffectiveDay ≤ x.taxpayerEligibilityTestDay ∧
    ∀ d, x.firstDayNoLongerEffective = some d → x.taxpayerEligibilityTestDay < d) fun r =>
    r.opening = x.openingBalance ∧ recordedYear x.paymentEntries r.payments ∧
    r.closing + (r.payments.map Prod.snd).sum = r.opening + x.netNonpaymentDebitsInYear

theorem annualStatement_agrees (p : Account) (article : String) (x : YearAccount) (y : Outcome RequiredAnnualStatement) :
    annualStatementRun p article x = y ↔ annualStatementLaw p article x y := by
  apply effect_agrees
  · cases x.firstDayNoLongerEffective <;> simp <;> grind
  · rintro ⟨a,b,c⟩
    rw [RequiredAnnualStatement.mk.injEq, ← recorded_agrees]
    grind

def annualStatementAccount (p : Account) (s : String) : YearAccount :=
  ⟨p,s,true,-1,some 366,365,500,[(0,3),(1,60),(365,45),(366,7)],2⟩

def annualInstallment (p : Account) (s : String) : Rule :=
  rule (annualStatementLaw p s) (annualStatementRun p s) (annualStatement_agrees p s) (annualStatementAccount p s)

theorem annualStatement_year_edges :
    annualStatementRun .sales "6832" (annualStatementAccount .sales "6832") =
      .ordinary ⟨500,[(1,60),(365,45)],397⟩ ∧
    annualStatementRun .sales "6832" { annualStatementAccount .sales "6832" with firstDayNoLongerEffective := some 365 } =
      .outside := by decide +kernel

end TaxLaw.CheckCalifornia
