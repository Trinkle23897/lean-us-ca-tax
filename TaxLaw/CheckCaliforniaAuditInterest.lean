import TaxLaw.CheckCaliforniaAuditSelection

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- Run for each liability period and each ordinarily applicable rate.
    Dates use signed day numbers with the same origin throughout. -/
structure AuditAccount where
  account : Account
  role : AuditActor
  beganManagedAudit : Bool
  completed : Bool
  verifiedByAgency : Bool
  agreementVoidedByAgency : Bool
  failedRequirementNumbers : List Nat
  periodStart : Int
  periodEnd : Int
  liabilityDay : Int
  unpaidCents : Nat
  ordinaryAnnualBasisPoints : Nat
  chargeableMonthsAtThisRateIncludingFractions : Nat
  instructedPaymentStart : Int
  instructedPaymentEnd : Int
  paymentInstructionWithdrawn : Bool
  deriving Repr, ToJson, FromJson

structure AuditInterest where
  /-- When present, divide by 2 for the exact annual rate in basis points. -/
  reducedRateHalfBasisPoints : Option Nat
  reducedInterestInCentsOver240000 : Option Nat
  mustPayLiabilityAndInterestWithin : Option (Int × Int)
  agencyMayResumeExaminationUnderLaw : Bool
  deriving Repr, DecidableEq, ToJson

def auditInterestRun (p : Account) (x : AuditAccount) : Outcome AuditInterest :=
  if p != x.account || !(actors p).contains x.role || !x.beganManagedAudit then .outside
  else if x.periodEnd < x.periodStart || x.instructedPaymentEnd < x.instructedPaymentStart ||
      (x.verifiedByAgency && !x.completed) then
    .needs "Consistent audit verification record and ordered audit and payment periods"
  else
    let covered := x.completed && x.verifiedByAgency &&
      x.periodStart ≤ x.liabilityDay && x.liabilityDay ≤ x.periodEnd
    let reduce := covered && !x.agreementVoidedByAgency && x.unpaidCents > 0
    .ordinary ⟨if reduce then some x.ordinaryAnnualBasisPoints else none,
       if reduce then some (x.unpaidCents*x.ordinaryAnnualBasisPoints*x.chargeableMonthsAtThisRateIncludingFractions)
         else none,
       if covered && !x.paymentInstructionWithdrawn then some (x.instructedPaymentStart,x.instructedPaymentEnd) else none,
       x.agreementVoidedByAgency || !x.failedRequirementNumbers.isEmpty⟩

def auditInterestLaw (p : Account) (x : AuditAccount) (y : Outcome AuditInterest) : Prop :=
  let here := x.beganManagedAudit ∧ x.role ∈ actors p ∧ x.account = p
  let valid := x.periodStart ≤ x.periodEnd ∧ x.instructedPaymentStart ≤ x.instructedPaymentEnd ∧
    (x.verifiedByAgency → x.completed)
  let reviewed := x.liabilityDay ≤ x.periodEnd ∧ x.periodStart ≤ x.liabilityDay ∧
    x.verifiedByAgency ∧ x.completed
  let bearing := reviewed ∧ ¬x.agreementVoidedByAgency
  let due := reviewed ∧ ¬x.paymentInstructionWithdrawn
  match y with
  | .outside => ¬here
  | .needs q => here ∧ ¬valid ∧ q = "Consistent audit verification record and ordered audit and payment periods"
  | .special _ => False
  | .ordinary e => here ∧ valid ∧
    ((bearing ∧ x.unpaidCents ≠ 0 ∧ e.reducedRateHalfBasisPoints = some x.ordinaryAnnualBasisPoints) ∨
      ((¬bearing ∨ x.unpaidCents = 0) ∧ e.reducedRateHalfBasisPoints = none)) ∧
    ((bearing ∧ x.unpaidCents ≠ 0 ∧ e.reducedInterestInCentsOver240000 =
          some (x.unpaidCents*x.ordinaryAnnualBasisPoints*x.chargeableMonthsAtThisRateIncludingFractions)) ∨
      ((¬bearing ∨ x.unpaidCents = 0) ∧ e.reducedInterestInCentsOver240000 = none)) ∧
    ((due ∧ e.mustPayLiabilityAndInterestWithin = some (x.instructedPaymentStart,x.instructedPaymentEnd)) ∨
      (¬due ∧ e.mustPayLiabilityAndInterestWithin = none)) ∧
    (e.agencyMayResumeExaminationUnderLaw ↔ x.failedRequirementNumbers ≠ [] ∨ x.agreementVoidedByAgency)

theorem audit_interest_agrees (p : Account) (x : AuditAccount) (y : Outcome AuditInterest) :
    auditInterestRun p x = y ↔ auditInterestLaw p x y := by
  cases y with
  | ordinary e =>
    cases e
    simp [auditInterestRun,auditInterestLaw]
    split
    · grind
    · split <;> grind
  | outside | needs _ | special _ => simp [auditInterestRun,auditInterestLaw]; grind

def finalAudit (p : Account) : AuditAccount :=
  ⟨p,auditRole p,true,true,true,false,[],1,90,90,10000,900,12,95,105,false⟩

def auditInterest (p : Account) : Rule :=
  rule (auditInterestLaw p) (auditInterestRun p) (audit_interest_agrees p) (finalAudit p)

theorem period_and_verification :
    auditInterestRun .sales (finalAudit .sales) = .ordinary ⟨some 900,some (450*240000),some (95,105),false⟩ ∧
    auditInterestRun .sales {finalAudit .sales with liabilityDay := 91} = .ordinary ⟨none,none,none,false⟩ ∧
    auditInterestRun .energy {finalAudit .energy with agreementVoidedByAgency := true} =
      .ordinary ⟨none,none,some (95,105),true⟩ ∧
    auditInterestRun .oil {finalAudit .oil with verifiedByAgency := false, failedRequirementNumbers := [1]} =
      .ordinary ⟨none,none,none,true⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
