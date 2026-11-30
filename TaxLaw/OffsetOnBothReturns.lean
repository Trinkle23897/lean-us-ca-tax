import TaxLaw.CalendarRefundsOnBothReturns
import TaxLaw.ReciprocalCredit
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open ReleaseRefund
/-- One certified state income tax debt, after any FTB offset. Federal
    credits, support, and other agency debt precede the state referral.
    Amounts in whole dollars. No second state debt or §6402(f) claim. -/
structure ReliefAndDebt where
  claims : WithDisability
  offsets : Owing
  deriving Repr, FromJson, ToJson

structure AppliedRefund where
  federalAvailable : Nat
  stateAvailable : Nat
  applied : Split
  mustNotifyOfFederalDiversion : Bool
  deriving Repr, DecidableEq, ToJson

def useRecovery (a b : Nat) (x : Owing) :=
  let p := stateFirst a b x
  AppliedRefund.mk a b p (p.topToCalifornia>0)

def allocateFromClaims (q : ReliefAndDebt) :=
  (personalRecovery q.claims).map fun r =>
    useRecovery r.federalRecoverable r.californiaRecoverable q.offsets

theorem both_returns_after_offsets (q : ReliefAndDebt) (v : AppliedRefund) :
  allocateFromClaims q=some v ↔ ∃ r, personalRecovery q.claims=some r ∧
    v=useRecovery r.federalRecoverable r.californiaRecoverable q.offsets := by
  simp only [allocateFromClaims,Option.map_eq_some_iff]
  simp [eq_comm]

theorem protect_both_accounts (q : ReliefAndDebt) (v : AppliedRefund)
    (h : allocateFromClaims q=some v) :
    let p := v.applied
    p.stateCreditOld+p.topToCalifornia+p.oldStateTaxRemaining=q.offsets.oldCAIncomeTax ∧
    p.stateCreditOld+p.stateNextYear+p.stateCash=v.stateAvailable ∧
    p.usIncomeTaxCreditOld+p.support+p.agency+p.topToCalifornia+p.usNextYear+p.usCash=v.federalAvailable := by
  obtain ⟨r,_,rfl⟩ := (both_returns_after_offsets q v).mp h
  exact ⟨no_double_offset ..,allocated ..⟩

theorem reduction_requires_notice (x : Owing) (u c : Nat)
   (reduced : (stateFirst u c x).topToCalifornia>0) :
   x.certificationOfRemainder.caAddressOnThatFederalReturn ∧
   x.certificationOfRemainder.proposedByCertifiedMailReturnReceipt ∧
   x.certificationOfRemainder.daysToPresentEvidence≥60 := by
  by_cases h : qualifies x.certificationOfRemainder
  · simp [qualifies] at h;grind
  · simp [stateFirst,h] at reduced

def stateCertification (k : String) (x : Certified) : Option (Resolution Bool) :=
  if k="US:6402" then
    some ⟨qualifyingDebt x.debt,!qualifies x,false,true,false⟩
  else none

inductive Payee where
  | payer | bothAsOriginallyPaid | reorganizedMergedOrConsolidatedSuccessor
  | shareholdersOnDissolution | administratorsOrExecutors | otherSuccessor
  deriving Repr, ToJson, FromJson, DecidableEq

structure Reimbursement where
  rule19301 : Bool
  boardFindsOverpaymentOrNotRequired : Bool
  amount : Nat
  electedCreditOnAmountsThenDue : Nat
  recipient : Payee
  deriving Repr, FromJson, ToJson

inductive RefundAction where
  | notApplicableHere
  | refundBalance (amountCredited amountOwed : Nat) (recipient : Payee)
  | recordAndMayRefund (amountCredited amountRemaining : Nat) (recipient : Payee)
  deriving Repr, ToJson, DecidableEq

def stateRepayment (k : String) (q : Reimbursement) : Option (Resolution RefundAction) := do
  let isOver := k=="19301"
  guard (isOver || k=="19302")
  let payeeAllowed := match q.recipient with
    | .bothAsOriginallyPaid | .shareholdersOnDissolution => isOver
    | .administratorsOrExecutors | .otherSuccessor => !isOver
    | _ => true
  let applies := q.boardFindsOverpaymentOrNotRequired && q.rule19301==isOver
  guard (!applies || payeeAllowed)
  let n := min q.amount q.electedCreditOnAmountsThenDue
  let due := q.amount-n
  return ⟨applies,!isOver,.notApplicableHere,.refundBalance n due q.recipient,
                                   .recordAndMayRefund n due q.recipient⟩

def referred (daysToDispute : Nat) : Certified :=
  ⟨.uncollectedAssessment true true,true,true,daysToDispute,true,true⟩

def medicalAndDebt (daysToDispute : Nat) : ReliefAndDebt :=
  ⟨wageRecovery false 12,⟨1100,200,300,4000,true,referred daysToDispute,500,0⟩⟩

def movedToCA (daysToDispute : Nat) :=
  (allocateFromClaims (medicalAndDebt daysToDispute)).map fun r =>
    (r.applied.stateCreditOld,r.applied.topToCalifornia,r.applied.usCash,r.applied.oldStateTaxRemaining)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem another_day_to_contest :
   movedToCA 60=some (3444,556,2389,0) ∧ movedToCA 59=some (3444,0,2945,556) :=
   by decide +kernel

theorem federal_referral (k : String) (x : ReleaseRefund.Certified) (v : Bool) :
    resolve (stateCertification k) x=some v ↔ permits (stateCertification k) x v :=
  prescribed_effect (stateCertification k) x v

theorem payee_and_setoff (k : String) (x : Reimbursement) (v : RefundAction) :
    resolve (stateRepayment k) x=some v ↔ permits (stateRepayment k) x v :=
  prescribed_effect (stateRepayment k) x v
end TaxLaw.ReturnsAndCollectionLaw
