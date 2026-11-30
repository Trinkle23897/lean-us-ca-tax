import TaxLaw.PaymentsLedger
import TaxLaw.RefundProtection
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure
deriving instance Repr, FromJson, ToJson for Marketplace.Rebate

inductive Entitlement where
  | excess (componentsInCents : Marketplace.Rebate)
  | noLiability (paidAsTax : Bool)
  /-- All prior installments were correct. The remaining tax equals the
      amount of unpaid future installments. Amounts in cents. -/
  | installment (paidThisTime correct remaining : Nat)
  | fullTax (paid correctTax : Nat)
  | findings (meritsFactDecisionOrInterest usAdministrativeOrAccountingReview fraud arithmeticError chapter76CorD : Bool)
  | authorization (firstScheduling : Date)
  | abandoned (wouldPassToState estateOfDecedent affirmativelyShownOtherwise : Bool)
  | assistance (individualTitle26RefundOrAdvance federallyFundedBenefits : Bool) (received asOf : Date)
  deriving Repr, FromJson, ToJson

inductive RefundRule where
  | beyondScope
  | overpayments (refundableCreditExcess assessedOrCollectedAfterLimitation : Nat)
  | noLiabilityAloneCannotDisqualify
  | credit (againstUnpaid subjectTo6402 : Nat)
  | reviewBarred | noReviewBarHere
  | allowanceDate (day : Date)
  | barRefundAndInterest | noEscheatBar
  | exempt (income resources : Bool)
  deriving Repr, DecidableEq, ToJson

def allocateExcess (e remaining : Nat) :=
  RefundRule.credit (min e remaining) (e-remaining)

theorem priority_of_installments (e r a b : Nat) (h : allocateExcess e r = .credit a b) :
    a+b=e ∧ (b>0 → a=r) := by
  simp [allocateExcess] at h
  omega

/-- The two §6401 categories can overlap. Report them separately. -/
def refundEntitlement (k : String) : ProcedureRule Entitlement RefundRule
  | .excess q => do
    guard (k=="US:6401")
    let (c,p) := Marketplace.excess q
    return .onlyWhen true .beyondScope (.overpayments c p)
  | .noLiability paid => do
    guard (k=="US:6401")
    return .onlyWhen paid .beyondScope .noLiabilityAloneCannotDisqualify
  | .installment paid correct remaining => do
    guard (k=="US:6403")
    return .onlyWhen (paid>correct) (.credit 0 0) (allocateExcess (paid-correct) remaining)
  | .fullTax paid tax => do
    guard (k=="US:6403")
    return .onlyWhen (paid>tax) (.credit 0 0) (.credit 0 (paid-tax))
  | .findings item usOfficial fraud err exception76 => do
    guard (k=="US:6406")
    return ⟨item && usOfficial,fraud || err || exception76,.beyondScope,.reviewBarred,.noReviewBarHere⟩
  | .authorization firstDay => do
    guard (k=="US:6407" && firstDay.valid)
    return .onlyWhen true .beyondScope (.allowanceDate firstDay)
  | .abandoned toState estate shown => do
    guard (k=="US:6408" && !(shown && toState))
    return .onlyWhen (toState || (estate && !shown)) .noEscheatBar .barRefundAndInterest
  | .assistance payment program paid day => do
    guard (k=="US:6409" && paid.valid && day.valid && paid.stamp≤day.stamp)
    return ⟨payment && program,FilingCredit.twelveMonths paid day,
      .beyondScope,.exempt true false,.exempt true true⟩

def partnershipWithholding (jointElection : Bool) : Entitlement :=
  .excess ⟨50000,11000,32000,9000,8000,jointElection,750⟩
theorem credit_requires_joint_election_except_1446 :
    resolve (refundEntitlement "US:6401") (partnershipWithholding false)=some (.overpayments 2000 750) ∧
    resolve (refundEntitlement "US:6401") (partnershipWithholding true)=some (.overpayments 10000 750) :=
  by decide +kernel
theorem estate_needs_affirmative_evidence :
    resolve (refundEntitlement "US:6408") (.abandoned false true false)=some .barRefundAndInterest ∧
    resolve (refundEntitlement "US:6408") (.abandoned false true true)=some .noEscheatBar :=
  by decide +kernel
theorem different_benefit_horizons :
    resolve (refundEntitlement "US:6409") (.assistance true true ⟨2026,6,2⟩ ⟨2027,6,1⟩)=some (.exempt true true) ∧
    resolve (refundEntitlement "US:6409") (.assistance true true ⟨2026,6,2⟩ ⟨2027,6,2⟩)=some (.exempt true false) :=
  by decide +kernel

theorem federal_refund_authority (k : String) (x : Entitlement) (v : RefundRule) :
    resolve (refundEntitlement k) x=some v ↔ permits (refundEntitlement k) x v :=
  prescribed_effect (refundEntitlement k) x v
end TaxLaw.ReturnsAndCollectionLaw
