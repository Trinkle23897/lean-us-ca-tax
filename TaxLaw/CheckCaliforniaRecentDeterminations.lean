import TaxLaw.CheckCaliforniaSimpleRates
import TaxLaw.CheckCaliforniaDeficiencyService

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)

inductive Fault where
  | neither | negligentOrDisregard | fraudulentOrEvasive
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One period and fixed unpaid principal. Count the statutory months or
    fractions accruing in each half of 2025 before applying any offset. -/
structure Audit where
  account : Account
  assessmentIssued : Bool
  dissatisfiedWithFilingOrPayment : Bool
  requiredFilingAbsent : Bool
  requiredPaymentAbsent : Bool
  authorizedForOtherAgency : Bool
  authorizedNoReturnRequired : Bool
  periodClose : Date
  feeDue : Date
  additionalCents : Nat
  fault : Fault
  interestUnitsToJune : Nat
  interestUnitsFromJuly : Nat
  notice : NoticeDocument
  deriving Repr, ToJson, FromJson

structure Assessment where
  estimateAndDetermineRequired : Bool
  mayDetermineForOneOrMorePeriods : Bool
  mayBillWithoutOrdinaryReturn : Bool
  mayOffsetOverpaymentsAgainstTaxInterestPenalty : Bool
  writtenNoticeRequired : Bool
  includeEstimateInNotice : Bool
  methodCompletion : Option Int
  penaltyHundredthsOfCent : Nat
  interestStart : Date
  interest2025In1200thsOfCent : Nat
  deriving Repr, DecidableEq, ToJson

def trigger (estimate : Bool) (x : Audit) : Bool :=
  if estimate then x.requiredFilingAbsent
  else x.dissatisfiedWithFilingOrPayment ||
    (x.account != .alcohol && (x.requiredFilingAbsent || x.requiredPaymentAbsent))

def authorize (estimate : Bool) (x : Audit) : Prop :=
  (estimate ∧ x.requiredFilingAbsent) ∨
  (¬estimate ∧ (x.dissatisfiedWithFilingOrPayment ∨
    ((x.requiredPaymentAbsent ∨ x.requiredFilingAbsent) ∧ x.account ≠ .alcohol)))

theorem trigger_agrees (e : Bool) (x : Audit) : trigger e x ↔ authorize e x := by
  cases e <;> simp [trigger,authorize] <;> grind

def canBill (x : Audit) := x.account == .feeCollection &&
  (x.authorizedForOtherAgency || x.authorizedNoReturnRequired)

def rate (e : Bool) (f : Fault) : Nat :=
  (if e then 10 else 0) + match f with
    | .neither => 0
    | .negligentOrDisregard => 10
    | .fraudulentOrEvasive => 25

def firstDay (e : Bool) (x : Audit) : Date :=
  if x.account != .alcohol then x.feeDue
  else if e then {Procedure.months x.periodClose 1 with day := 15}
  else California.Statute.plusDays 15 x.periodClose

def auditAmount (e : Bool) (x : Audit) : Assessment :=
  let due := if x.assessmentIssued then x.additionalCents else 0
  ⟨e,trigger e x,canBill x,x.assessmentIssued,x.assessmentIssued,e && x.assessmentIssued,
   methodTime x.account x.notice,due * rate e x.fault,firstDay e x,
   due * (modifiedPercent 1 false*x.interestUnitsToJune + modifiedPercent 7 false*x.interestUnitsFromJuly)⟩

def additionalRate (e : Bool) (f : Fault) (n : Nat) : Prop :=
  (¬e ∧ ((f = .neither ∧ n = 0) ∨ (f = .negligentOrDisregard ∧ n = 10) ∨
    (f = .fraudulentOrEvasive ∧ n = 25))) ∨
  (e ∧ ((f = .neither ∧ n = 10) ∨ (f = .negligentOrDisregard ∧ n = 20) ∨
    (f = .fraudulentOrEvasive ∧ n = 35)))

theorem additionalRate_agrees (e : Bool) (f : Fault) (n : Nat) :
    rate e f = n ↔ additionalRate e f n := by
  cases e <;> cases f <;> simp [rate,additionalRate,eq_comm]

def liabilityFacts (e : Bool) (x : Audit) (a : Assessment) : Prop :=
  a.estimateAndDetermineRequired = e ∧ (a.mayDetermineForOneOrMorePeriods ↔ authorize e x) ∧
  (a.mayBillWithoutOrdinaryReturn ↔
    x.account = .feeCollection ∧ (x.authorizedNoReturnRequired ∨ x.authorizedForOtherAgency)) ∧
  a.mayOffsetOverpaymentsAgainstTaxInterestPenalty = x.assessmentIssued ∧
  a.writtenNoticeRequired = x.assessmentIssued ∧
  (a.includeEstimateInNotice ↔ x.assessmentIssued ∧ e) ∧
  (∀ t, a.methodCompletion = some t ↔ completedAt x.account x.notice t) ∧
  a.interestStart = firstDay e x ∧
  (if x.assessmentIssued then
    (∃ n, additionalRate e x.fault n ∧ a.penaltyHundredthsOfCent = n * x.additionalCents) ∧
    a.interest2025In1200thsOfCent =
      (11*x.interestUnitsToJune+10*x.interestUnitsFromJuly)*x.additionalCents
  else a.penaltyHundredthsOfCent = 0 ∧ a.interest2025In1200thsOfCent = 0)

def dateComplete (x : Audit) := if x.account == .alcohol then x.periodClose.valid else x.feeDue.valid

def auditRun (p : Account) (e : Bool) (x : Audit) : Outcome Assessment :=
  recordWhen (p == x.account && (trigger e x || canBill x)) (dateComplete x)
    "Supply the reporting period close or payment due date." (auditAmount e x)

def auditLaw (p : Account) (e : Bool) (x : Audit) :=
  recordLaw ((authorize e x ∨ canBill x) ∧ x.account = p) (dateComplete x)
    "Supply the reporting period close or payment due date." (liabilityFacts e x)

theorem audit_agrees (p : Account) (e : Bool) (x : Audit) (y : Outcome Assessment) :
    auditRun p e x = y ↔ auditLaw p e x y := by
  apply record_agrees
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,trigger_agrees]; grind
  · rfl
  · rintro ⟨s,d,b,o,w,i,m,a,f,h⟩
    simp only [auditAmount,Assessment.mk.injEq,liabilityFacts,←methodTime_agrees,
      ←additionalRate_agrees,←trigger_agrees]
    rw [option_iff_some _ m,bool_equivalence _ d,bool_equivalence _ b,bool_equivalence _ i]
    cases x.assessmentIssued <;> simp [modifiedPercent,federalBase2025,canBill] <;> grind

def deficiencyExample (p : Account) (e : Bool) : Audit :=
  ⟨p,true,true,e,e,false,false,⟨2025,5,31⟩,⟨2025,6,15⟩,200000,
    .fraudulentOrEvasive,1,1,⟨true,false,.portal 33 false true true⟩⟩

def surcharge (p : Account) (estimate : Bool) : Rule :=
  rule (auditLaw p estimate) (auditRun p estimate) (audit_agrees p estimate) (deficiencyExample p estimate)

theorem alcohol_nonfiling_adds_ten :
    rate false .fraudulentOrEvasive = 25 ∧ rate true .fraudulentOrEvasive = 35 ∧
    (auditAmount true (deficiencyExample .alcohol true)).interest2025In1200thsOfCent = 4200000 :=
  by decide +kernel

end TaxLaw.CheckCalifornia.Recent
