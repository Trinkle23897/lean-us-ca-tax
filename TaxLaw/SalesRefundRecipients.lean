import TaxLaw.SalesRefund
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Procedure
deriving instance Repr, FromJson, ToJson for
  Procedure.Reason,RecordedRefund,Repayment,RetailError,Vendor,MobileRefund,Invalidation
deriving instance Repr, DecidableEq, ToJson for Procedure.Process,Procedure.Disposition,Procedure.Cancellation

inductive SellerRepayment where
  | statutory (repayment : Repayment)
  | reimbursement (r : RetailError)
  | mobileHome (r : MobileRefund)
  | vendor (v : Vendor)
  | cancellation (v : Invalidation)
  deriving Repr, FromJson, ToJson

inductive RecipientOrder where
  | outsideProvision
  | department (result : Procedure.Process)
  | seller (result : Procedure.Disposition)
  | toPurchaser (amount : Nat)
  | blockedForVendorProof (needsProof : Bool)
  | cancelAndRecord (result : Procedure.Cancellation)
  deriving Repr, ToJson, DecidableEq

/-- A Procedure rule with a false trigger supplies no authority. -/
def invoke {X Y Z : Type} (r : Rule X Y) (x : X) (outside : Z) (action : Y → Z) : Resolution Z :=
  ⟨r.trigger x,r.exception x,outside,action (r.ordinary x),action (r.special x)⟩

theorem invoke_with_authority {X Y Z : Type} (r : Rule X Y) (x : X) (outside : Z) (f : Y → Z)
    (h : r.trigger x) : (invoke r x outside f).result=f (branch r x) := by
  cases a : r.exception x <;> simp [invoke,Resolution.result,branch,h,a]

def recipientRule (k : String) : ProcedureRule SellerRepayment RecipientOrder
  | .statutory q => do
    guard (k=="6901")
    return invoke dutyToRepay q .outsideProvision .department
  | .reimbursement q => do
    guard (k=="6901.5" && q.remittedToState≤q.actuallyPaidExcessRepresentedAsReimbursement)
    return invoke reimbursement q .outsideProvision .seller
  | .mobileHome q => do
    guard (k=="6902.1" && q.registrationTransferred.valid && q.claimed.valid &&
      q.registrationTransferred.stamp≤q.claimed.stamp)
    return invoke mobile q .outsideProvision .toPurchaser
  | .vendor q => do
    guard (k=="6903")
    return invoke barVendorClaim q .outsideProvision .blockedForVendorProof
  | .cancellation q => do
    guard (k=="6981")
    return invoke cancelIllegal q .outsideProvision .cancelAndRecord

theorem same_transaction_limits_credit (x : RetailError)
    (r : x.refusesOrFailsToReturnMistakenOrKnowingExcess) :
    let d := returnExcess x
    d.mustReturnToCustomer=0 ∧ d.creditedOnSameTransaction≤x.sameTransactionDueAndPayable ∧
    d.creditedOnSameTransaction+d.balanceObligationToState=min d.mustRemitInstead x.remittedToState := by
  simp [returnExcess,r]
  omega

def bigCorrection (amount : Nat) : SellerRepayment :=
  .statutory (.agency ⟨true,"payer",amount,1450000,.taxInterestOrPenaltyNotDue,amount⟩)

theorem agency_first_credits_duties :
  resolve (recipientRule "6901") (bigCorrection 5000000)=
    some (.department (.certifyCreditRefundToPayerOrSuccessor "payer" 1450000 3550000 0)) ∧
  resolve (recipientRule "6901") (bigCorrection 5000001)=
    some (.department (.certifyCreditRefundToPayerOrSuccessor "payer" 1450000 3550001 10)) ∧
  resolve (recipientRule "6901") (.statutory (.purchaser true 700 700))=
    some (.department (.creditOrRefundPurchaser 700 0)) := by decide +kernel

theorem paid_on_determination :
  resolve (recipientRule "6903") (.vendor ⟨true,true,false,false⟩)=some (.blockedForVendorProof true) ∧
  resolve (recipientRule "6903") (.vendor ⟨true,true,true,false⟩)=some (.blockedForVendorProof false) :=
  by decide +kernel

theorem refund_recipient_and_duties (k : String) (x : SellerRepayment) (v : RecipientOrder) :
    resolve (recipientRule k) x=some v ↔ permits (recipientRule k) x v :=
  prescribed_effect (recipientRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
