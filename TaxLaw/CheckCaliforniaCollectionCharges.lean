import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive ErroneousAct where
  | levy | noticeToWithhold | processing | collection | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ChargeReason where
  | complyingWithInstructions | overdraft | otherBankCharge | otherThirdPartyCheckCharge | otherBusinessCharge
  deriving Repr, DecidableEq, ToJson, FromJson

structure ExpenseEvidence where
  reason : ChargeReason
  directResultOfError : Bool
  unrelatedBusiness : Bool
  ordinaryCourse : Bool
  customary : Bool
  reasonable : Bool
  paidCents : Nat
  /-- Of the charges actually paid, amounts subsequently waived or reimbursed, counting each cent once. -/
  paidPortionLaterWaivedOrRepaidCents : Nat
  otherwiseReimbursedCents : Nat
  deriving Repr, ToJson, FromJson

def admissibleExpense (p : Account) (e : ExpenseEvidence) : Bool :=
  let special := match e.reason with
    | .complyingWithInstructions => e.customary
    | .overdraft => e.reasonable
    | .otherThirdPartyCheckCharge => p == .income || e.reasonable
    | .otherBankCharge => true
    | .otherBusinessCharge => p == .income
  e.directResultOfError && special &&
    (p != .income || (e.unrelatedBusiness && e.ordinaryCourse && e.customary))

def expenseLimits (p : Account) (e : ExpenseEvidence) : Prop :=
  e.directResultOfError ∧ (p = .income → e.ordinaryCourse ∧ e.customary ∧ e.unrelatedBusiness) ∧
    (e.reason = .complyingWithInstructions → e.customary) ∧ (e.reason = .overdraft → e.reasonable) ∧
    (e.reason = .otherThirdPartyCheckCharge → p ≠ .income → e.reasonable) ∧
    (e.reason = .otherBusinessCharge → p = .income)

theorem admissibleExpense_agrees (p : Account) (e : ExpenseEvidence) :
    admissibleExpense p e = true ↔ expenseLimits p e := by
  unfold admissibleExpense expenseLimits
  cases e.reason <;> simp <;> grind

def chargeCeiling (p : Account) (e : ExpenseEvidence) : Nat :=
  if admissibleExpense p e then
    e.paidCents - e.paidPortionLaterWaivedOrRepaidCents -
      (if p == .income then e.otherwiseReimbursedCents else 0)
  else 0

def actuallyBorne (p : Account) (e : ExpenseEvidence) (n : Nat) : Prop :=
  let reductions := (if p = .income then e.otherwiseReimbursedCents else 0) +
    e.paidPortionLaterWaivedOrRepaidCents
  (¬expenseLimits p e ∧ n = 0) ∨
    (expenseLimits p e ∧ n + min e.paidCents reductions = e.paidCents)

theorem chargeCeiling_agrees (p : Account) (e : ExpenseEvidence) (n : Nat) :
    chargeCeiling p e = n ↔ actuallyBorne p e n := by
  simp [chargeCeiling,actuallyBorne,← admissibleExpense_agrees]; grind

structure ErrorClaim where
  account : Account
  taxpayerOrFeePayer : Bool
  erroneousAct : ErroneousAct
  actionDay : Int
  chargeDay : Int
  expense : ExpenseEvidence
  ftbGrantedExtensionThrough : Option Int
  consecutiveHolidaysAtDeadline : Nat
  filedWithAgencyDay : Option Int
  agencyReceivedDay : Option Int
  prescribedForm : Bool
  agencyFoundItsErrorCausedAction : Bool
  agencyVerifiedPriorResponsesToEachContact : List Bool
  agencyVerifiedPriorSufficientEvidenceForEachRequest : List Bool
  agencyWaivedResponseRequirementForReasonableCause : Bool
  denied : Bool
  deriving Repr, ToJson, FromJson

def finalExpenseClaimDay (p : Account) (x : ErrorClaim) : Int :=
  let normal := if p == .income then x.actionDay + 90 else x.chargeDay + 90
  let endDay := if p == .income then max normal (x.ftbGrantedExtensionThrough.getD normal) else normal
  endDay + x.consecutiveHolidaysAtDeadline

def expenseDeadline (p : Account) (x : ErrorClaim) (last : Int) : Prop :=
  let d := last - x.consecutiveHolidaysAtDeadline
  (p ≠ .income ∧ d = 90 + x.chargeDay) ∨ (p = .income ∧
    ((d = 90 + x.actionDay ∧ ∀ a, x.ftbGrantedExtensionThrough = some a → a ≤ d) ∨
     (x.ftbGrantedExtensionThrough = some d ∧ d ≥ x.actionDay + 90)))

theorem expenseDeadline_agrees (p : Account) (x : ErrorClaim) (d : Int) :
    finalExpenseClaimDay p x = d ↔ expenseDeadline p x d := by
  unfold finalExpenseClaimDay expenseDeadline
  cases x.ftbGrantedExtensionThrough <;> simp <;> grind

def mayGrantExpense (p : Account) (x : ErrorClaim) : Bool :=
  x.prescribedForm && x.agencyFoundItsErrorCausedAction &&
    (x.agencyWaivedResponseRequirementForReasonableCause ||
      (x.agencyVerifiedPriorResponsesToEachContact.all id && x.agencyVerifiedPriorSufficientEvidenceForEachRequest.all id)) &&
    x.filedWithAgencyDay.any (fun d => x.chargeDay ≤ d && d ≤ finalExpenseClaimDay p x)

def prerequisitesForExpenses (x : ErrorClaim) (last : Int) : Prop :=
  (∃ d, x.filedWithAgencyDay = some d ∧ d ≥ x.chargeDay ∧ d ≤ last) ∧
    x.agencyFoundItsErrorCausedAction ∧ x.prescribedForm ∧
    (x.agencyWaivedResponseRequirementForReasonableCause ∨
      (∀ b ∈ x.agencyVerifiedPriorResponsesToEachContact, b = true) ∧
      (∀ b ∈ x.agencyVerifiedPriorSufficientEvidenceForEachRequest, b = true))

theorem expenseRequirements_agree (p : Account) (x : ErrorClaim) :
    mayGrantExpense p x = true ↔ prerequisitesForExpenses x (finalExpenseClaimDay p x) := by
  unfold mayGrantExpense prerequisitesForExpenses
  cases x.filedWithAgencyDay <;> simp; grind

structure BankReimbursement where
  filingDeadlineDay : Int
  thisSectionAllowsAgencyToExtendFiling : Bool
  chargeEligibleToClaimCents : Nat
  mayGrantUpToCents : Nat
  mustRespondByDay : Option Int
  writtenDenialReasonsRequired : Bool
  deriving Repr, DecidableEq, ToJson

def chargeRun (p : Account) (x : ErrorClaim) : Outcome BankReimbursement :=
  let income := p == .income
  let covered := p == x.account && x.erroneousAct != .other && (income || x.taxpayerOrFeePayer) &&
    (!income || x.erroneousAct != .noticeToWithhold)
  let n := chargeCeiling p x.expense
  recordWhen covered (x.actionDay ≤ x.chargeDay) "Order of erroneous action and charge"
    ⟨finalExpenseClaimDay p x,income,n,if mayGrantExpense p x then n else 0,
      x.agencyReceivedDay.map (·+30),x.denied⟩

def chargeLaw (p : Account) (x : ErrorClaim) : Outcome BankReimbursement → Prop :=
  recordLaw (p = x.account ∧ (p = .income ∨ x.taxpayerOrFeePayer) ∧
    (x.erroneousAct ∈ [ErroneousAct.collection,.levy,.processing] ∨
     (p ≠ .income ∧ x.erroneousAct = .noticeToWithhold)))
    (x.chargeDay ≥ x.actionDay) "Order of erroneous action and charge" fun r =>
      (r.thisSectionAllowsAgencyToExtendFiling ↔ p = .income) ∧
      expenseDeadline p x r.filingDeadlineDay ∧ actuallyBorne p x.expense r.chargeEligibleToClaimCents ∧
      (prerequisitesForExpenses x r.filingDeadlineDay → r.mayGrantUpToCents = r.chargeEligibleToClaimCents) ∧
      (¬prerequisitesForExpenses x r.filingDeadlineDay → r.mayGrantUpToCents = 0) ∧
      (∀ d, r.mustRespondByDay = some d ↔ x.agencyReceivedDay = some (d-30)) ∧
      r.writtenDenialReasonsRequired = x.denied

theorem charge_agrees (p : Account) (x : ErrorClaim) (y : Outcome BankReimbursement) :
    chargeRun p x = y ↔ chargeLaw p x y := by
  apply record_agrees
  · cases x.erroneousAct <;> simp <;> grind
  · simp
  · rintro ⟨d,a,n,m,b,c⟩
    rw [BankReimbursement.mk.injEq, bool_equivalence _ a,option_iff_some]
    have h := expenseRequirements_agree p x
    simp only [← expenseDeadline_agrees,← chargeCeiling_agrees]
    cases x.agencyReceivedDay <;> simp <;> grind

def chargeExample (p : Account) : ErrorClaim :=
  ⟨p,true,.levy,71,78,⟨.overdraft,true,true,true,true,true,7000,3100,0⟩,none,0,some 165,some 165,
    true,true,[true],[true],false,false⟩

def bankExpense (p : Account) : Rule :=
  rule (chargeLaw p) (chargeRun p) (charge_agrees p) (chargeExample p)

theorem charge_date_or_levy_date :
    chargeRun .income (chargeExample .income) = .ordinary ⟨161,true,3900,0,some 195,false⟩ ∧
    chargeRun .sales (chargeExample .sales) = .ordinary ⟨168,false,3900,3900,some 195,false⟩ ∧
    chargeRun .income {chargeExample .income with ftbGrantedExtensionThrough := some 165} =
       .ordinary ⟨165,true,3900,3900,some 195,false⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
