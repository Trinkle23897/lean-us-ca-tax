import TaxLaw.CheckCorporateRelatedExemptParties
import TaxLaw.LossAndRenewalOfExemption

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace NonprofitTransactions

open EntityIncomeLaw (UnderReview PlanCategory subjectPlan)

structure Deal where
  actor : UnderReview
  parties : List Party
  activity : TaxExempt.Action
  amountLent : Option Lending
  deriving Repr, ToJson, FromJson

def supplemental (x : Deal) := x.actor.category == .supplementalTrust && x.actor.trust

def debtAmount (x : Deal) : Option Nat :=
  match x.activity with
  | .lend .. => x.amountLent.map (counted (supplemental x))
  | _ => some 0

def DebtOnThisDeal (x : Deal) (a : Nat) :=
  match x.activity with
  | .lend .. => ∃ q, x.amountLent = some q ∧ ChargeablePrincipal (supplemental x) q a
  | _ => a = 0

theorem secured_or_chargeable (x : Deal) (a : Nat) :
    debtAmount x = some a ↔ DebtOnThisDeal x a := by
  cases h : x.activity <;> simp [debtAmount,DebtOnThisDeal,h,Option.map_eq_some_iff,lease_or_plan] <;> grind

def nonzeroTransfer (x : TaxExempt.Action) (debt : Nat) :=
  match x with
  | .lend .. => decide (0 < debt)
  | _ => true

structure Conduct where
  subjectToPlanRules : Bool
  relatedParty : Bool
  countedPrincipal : Nat
  prohibitedTransaction : Bool
  deriving Repr, ToJson, DecidableEq

def transaction (x : Deal) : Option Conduct :=
  (debtAmount x).map fun a =>
    let subject := subjectPlan x.actor
    let related := x.parties.any (principal x.actor.trust)
    let n := supplemental x
    ⟨subject,related,a,subject && related && nonzeroTransfer x.activity a && TaxExempt.suspectWith n n x.activity⟩

def AtRisk (x : Deal) (v : Conduct) :=
  v.subjectToPlanRules = subjectPlan x.actor ∧
  (v.relatedParty ↔ ∃ p ∈ x.parties, Related x.actor.trust p) ∧
  DebtOnThisDeal x v.countedPrincipal ∧
  (v.prohibitedTransaction ↔ v.relatedParty ∧ v.subjectToPlanRules ∧
    nonzeroTransfer x.activity v.countedPrincipal ∧ EntityIncomeLaw.suspectInvestment (supplemental x) x.activity)

theorem dealings_and_amount (x : Deal) (v : Conduct) :
    transaction x = some v ↔ AtRisk x v := by
  have s : TaxExempt.suspectWith (supplemental x) (supplemental x) x.activity ↔
      EntityIncomeLaw.suspectInvestment (supplemental x) x.activity := by
    cases x.activity <;> simp [TaxExempt.suspectWith,EntityIncomeLaw.suspectInvestment] <;> grind
  have people : x.parties.any (principal x.actor.trust) ↔ ∃ p ∈ x.parties, Related x.actor.trust p := by
    simp [List.any_eq_true,either_half]
  cases v
  simp [transaction,AtRisk,Option.map_eq_some_iff,←secured_or_chargeable,←people,←s]
  grind

def loan : Deal :=
  let s := EntityIncomeLaw.relatedBond 25001
  ⟨s.organization,[.controlledCompany .creator 30 100 50 100],s.activity,some (.regular 500000)⟩

def dealing := established "核实借款金额和特殊计划债务" dealings_and_amount loan

/-- Periods are monotonically ordered identifiers, for example
    the first day of each taxable period, including short years. -/
structure Events where
  deal : Deal
  transactionDate : California.Date
  transactionPeriod : Nat
  currentPeriod : Nat
  notifiedOfTransaction : Option Nat
  purposeToDivert : Bool
  substantialShareOfAssetsOrIncome : Bool
  receivedDenialForThisViolation : Option Nat
  effectivePeriodOfDenial : Option Nat
  claimFiledUnderFTBRegulationsAfterDenial : Option Nat
  boardSatisfiedNoKnowingRepeat : Bool
  deriving Repr, ToJson, FromJson

def decideStatus (x : Events) (c : Conduct) : EntityIncomeLaw.RevocationTest :=
  let cutoff := if x.deal.actor.category == .charity then 19510101 else 19601231
  let ground := c.prohibitedTransaction && x.transactionDate.stamp > cutoff && x.transactionPeriod ≤ x.currentPeriod
  let immediate := x.purposeToDivert && x.substantialShareOfAssetsOrIncome
  let barred := ground && (immediate || x.notifiedOfTransaction.any (· < x.currentPeriod))
  let eligible := ground && x.receivedDenialForThisViolation.any
    (fun n => n ≤ x.currentPeriod && x.effectivePeriodOfDenial.any
      (fun d => n < d || n < x.currentPeriod))
  let restored := eligible && x.boardSatisfiedNoKnowingRepeat &&
    x.claimFiledUnderFTBRegulationsAfterDenial.any (fun f =>
      f < x.currentPeriod && x.receivedDenialForThisViolation.any (· ≤ f))
  ⟨ground,barred,eligible,restored,barred && !restored⟩

def StatusChange (x : Events) (c : Conduct) (v : EntityIncomeLaw.RevocationTest) :=
  (v.denialGroundByClassDateAndConduct ↔ c.prohibitedTransaction ∧ x.transactionPeriod ≤ x.currentPeriod ∧
    ((x.deal.actor.category = .charity ∧ 19510101 < x.transactionDate.stamp) ∨
     (x.deal.actor.category ≠ .charity ∧ 19601231 < x.transactionDate.stamp))) ∧
  (v.subjectInYearBeforeRestoration ↔ v.denialGroundByClassDateAndConduct ∧
    ((∃ n, x.notifiedOfTransaction = some n ∧ n < x.currentPeriod) ∨
     (x.purposeToDivert ∧ x.substantialShareOfAssetsOrIncome))) ∧
  (v.maySeekRelief ↔ v.denialGroundByClassDateAndConduct ∧
    ∃ n d, x.receivedDenialForThisViolation = some n ∧ n ≤ x.currentPeriod ∧
      x.effectivePeriodOfDenial = some d ∧ (n < d ∨ n < x.currentPeriod)) ∧
  (v.reinstatedInYear ↔ v.maySeekRelief ∧ x.boardSatisfiedNoKnowingRepeat ∧
    ∃ f, x.claimFiledUnderFTBRegulationsAfterDenial = some f ∧ f < x.currentPeriod ∧
       ∃ n, x.receivedDenialForThisViolation = some n ∧ n ≤ f) ∧
  (v.denialInEffect ↔ v.subjectInYearBeforeRestoration ∧ ¬v.reinstatedInYear)

theorem order_of_events (x : Events) (c : Conduct) (v : EntityIncomeLaw.RevocationTest) :
    decideStatus x c = v ↔ StatusChange x c v := by
  have witness (q : Option Nat) (p : Nat → Bool) : q.any p ↔ ∃ n, q = some n ∧ p n := by
    cases q <;> simp
  have self : StatusChange x c (decideStatus x c) := by
    let q := decideStatus x c
    refine ⟨?_,?_,?_,?_,?_⟩
    · by_cases f : x.deal.actor.category = .charity <;> simp [decideStatus,f] <;> grind
    · change (q.denialGroundByClassDateAndConduct &&
          ((x.purposeToDivert && x.substantialShareOfAssetsOrIncome) ||
          x.notifiedOfTransaction.any (· < x.currentPeriod))) ↔ _
      simp [q,witness,or_comm]
    · change (q.denialGroundByClassDateAndConduct && x.receivedDenialForThisViolation.any
          (fun n => n ≤ x.currentPeriod && x.effectivePeriodOfDenial.any
      (fun d => n < d || n < x.currentPeriod))) ↔ _
      simp [q,witness]
    · change (q.maySeekRelief && x.boardSatisfiedNoKnowingRepeat &&
        x.claimFiledUnderFTBRegulationsAfterDenial.any (fun f =>
      f < x.currentPeriod && x.receivedDenialForThisViolation.any (· ≤ f))) ↔ _
      simp [q,witness,and_assoc]
    · change (q.subjectInYearBeforeRestoration && !q.reinstatedInYear) ↔ _
      simp [q]
  constructor
  · intro same
    rwa [same] at self
  · intro h
    generalize decideStatus x c = u at self ⊢
    unfold StatusChange at h self
    have ground := Bool.eq_iff_iff.mpr (self.1.trans h.1.symm)
    rw [ground] at self
    have barred := Bool.eq_iff_iff.mpr (self.2.1.trans h.2.1.symm)
    have eligible := Bool.eq_iff_iff.mpr (self.2.2.1.trans h.2.2.1.symm)
    rw [barred,eligible] at self
    have restored := Bool.eq_iff_iff.mpr (self.2.2.2.1.trans h.2.2.2.1.symm)
    rw [restored] at self
    have denial := Bool.eq_iff_iff.mpr (self.2.2.2.2.trans h.2.2.2.2.symm)
    cases v; cases u
    simp_all

def afterEvents (x : Events) : Option EntityIncomeLaw.RevocationTest :=
  if !x.transactionDate.valid then none else (transaction x.deal).map (decideStatus x)

theorem denial_notice_recovery (x : Events) (v : EntityIncomeLaw.RevocationTest) :
    afterEvents x = some v ↔ x.transactionDate.valid ∧
      ∃ c, AtRisk x.deal c ∧ StatusChange x c v := by
  simp [afterEvents,Option.map_eq_some_iff,dealings_and_amount,order_of_events]

def caseRecord : Events :=
  ⟨loan,⟨2023,4,12⟩,2023,2025,some 2023,false,true,some 2023,some 2024,some 2025,true⟩
def status := established "核实交易日期和归属于计划的贷款" denial_notice_recovery caseRecord

theorem exclusion_does_not_erase_other_deal :
    (transaction {loan with amountLent := some (.plan true true 10000 0 0 0)}).map (·.prohibitedTransaction) =
      some false ∧
    (afterEvents caseRecord).map (·.denialInEffect) = some true ∧
    (afterEvents {caseRecord with claimFiledUnderFTBRegulationsAfterDenial := some 2024}).map (·.denialInEffect) =
      some false := by decide +kernel

theorem continuing_immediate_denial :
    let event := { caseRecord with
      purposeToDivert := true
      effectivePeriodOfDenial := some 2023
      claimFiledUnderFTBRegulationsAfterDenial := some 2024 }
    (afterEvents {event with currentPeriod := 2024}).map (·.denialInEffect) = some true ∧
    (afterEvents event).map (·.reinstatedInYear) = some true ∧
    (afterEvents {event with claimFiledUnderFTBRegulationsAfterDenial := some 2022}).map (·.reinstatedInYear) =
      some false := by decide +kernel

structure Holding where
  category : PlanCategory
  form : EntityIncomeLaw.FormOfTaxpayer
  currentAndPriorIncomeAccumulated : Nat
  paidByClose : Nat
  remainingAmountOrDurationUnreasonableForPurpose : Bool
  remainderSubstantiallyUsedOutsidePurpose : Bool
  investmentsEndangerPurpose : Bool
  deriving Repr, ToJson, FromJson

def retention (x : Holding) :=
  EntityIncomeLaw.holdingBar ⟨x.category == .charity && EntityIncomeLaw.caTariff x.form != .outside,
    x.currentAndPriorIncomeAccumulated,x.paidByClose,
    x.remainingAmountOrDurationUnreasonableForPurpose,x.remainderSubstantiallyUsedOutsidePurpose,
    x.investmentsEndangerPurpose⟩

theorem retained_at_close (x : Holding) (bar : Bool) : some (retention x) = some bar ↔
    (bar ↔ x.category = .charity ∧ x.form ∈ [EntityIncomeLaw.FormOfTaxpayer.corporation,.association,.businessTrust,.ordinaryTrust] ∧
      x.paidByClose < x.currentAndPriorIncomeAccumulated ∧
      (x.remainderSubstantiallyUsedOutsidePurpose ∨ x.investmentsEndangerPurpose ∨
       x.remainingAmountOrDurationUnreasonableForPurpose)) := by
  unfold retention
  rw [EntityIncomeLaw.denied_on_accumulation]
  cases h : x.form <;> simp [EntityIncomeLaw.caTariff] <;> grind

def accumulation := established "" retained_at_close ⟨.charity,.association,10000,9999,false,true,false⟩

end NonprofitTransactions
end TaxLaw.CheckCorporate
