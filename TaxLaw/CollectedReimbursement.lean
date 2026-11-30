import TaxLaw.ExciseOverpayments

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

-- One payment and the debt arising from the same subject. The two
-- identifiers refer to the transaction, activity, or solid waste specified
-- by this part. The other part of a partly corrected payment is excluded.
structure ReimbursementCharge where
  presentedAsReimbursementUnderPart : Bool
  tobaccoProductsDistribution : Bool
  collectingTaxOrFeePayerUnderPart : Bool
  paidCents : Nat
  legallyDueReimbursementCents : Nat
  returnedCents : Nat
  knowinglyOrMistakenlyComputed : Bool
  boardConfirmedExcessAndNotified : Bool
  customerConfirmedExcessAndNotified : Bool
  failedOrRefusedReturn : Bool
  remittedCents : Nat
  chargeSubject : Nat
  offsetSubject : Nat
  recipientPayableCents : Nat
  customerPayableCents : Nat
  publicResources48008 : Bool
  deriving Repr, ToJson, FromJson

def reverseCharge (src : String) (q : ReimbursementCharge) :=
  let parties := if src == "30361.5" then q.tobaccoProductsDistribution
                 else q.collectingTaxOrFeePayerUnderPart || src == "6901.5"
  let notice := q.boardConfirmedExcessAndNotified || q.customerConfirmedExcessAndNotified
  let same := q.chargeSubject == q.offsetSubject
  let x : ExciseReimbursement.ExcessCharged :=
    ⟨parties && notice && q.presentedAsReimbursementUnderPart,
     q.paidCents-q.legallyDueReimbursementCents-q.returnedCents,
     q.failedOrRefusedReturn && q.knowinglyOrMistakenlyComputed,
     q.remittedCents,if same then q.recipientPayableCents else 0,
     if same then q.customerPayableCents else 0,q.publicResources48008⟩
  ExciseReimbursement.reversePayment (src == "30361.5") (src == "45651.5") x
def returnedChargeRows (src subject : String) (q : ReimbursementCharge) : Plan Effect :=
  let (refund,remit,credit,balance) := reverseCharge src q
  let collection := if src == "45651.5" then "Board of Equalization" else "state"
  let actor := if src == "8127.5" then "Controller" else "board"
  let payee := if src == "30361.5" then "customer" else "remitter"
  let qualifier := if src == "6901.5" then " notwithstanding §6904(b)." else "."
  ⟨src,[[
    clause (refund > 0) False (.instruction "Return this outstanding excess to the customer."),
    clause (refund > 0) False (.cents refund),
    clause (remit > 0) False (.instruction ("Remit the excess to the " ++ collection ++ ". Remaining amount to send.")),
    clause (remit > 0) False (.cents (remit-q.remittedCents)),
    clause (credit > 0) False (.instruction ("The " ++ actor ++ " credits the " ++ payee ++
      "'s due and payable debt under this part for the same " ++ subject ++ qualifier)),
    clause (credit > 0) False (.cents credit),
    clause (balance > 0) False (.instruction "The excess after credit constitutes an obligation of the remitter to the state. Apply amounts already remitted."),
    clause (balance > 0) False (.cents balance),
    clause (src == "45651.5" && q.publicResources48008) False (.review "Apply Public Resources Code §48008 to this waste.")]]⟩
def chargeExample : ReimbursementCharge :=
  ⟨true,true,true,700,400,30,true,false,true,true,270,4,4,120,60,false⟩
theorem customer_and_collector_offsets :
    reverseCharge "30361.5" chargeExample = (0,270,60,210) ∧
    reverseCharge "30361.5" {chargeExample with tobaccoProductsDistribution := false} = (0,0,0,0) ∧
    reverseCharge "43451.5" chargeExample = (0,270,120,150) ∧
    reverseCharge "6901.5" {chargeExample with offsetSubject := 5} = (0,270,0,270) ∧
    reverseCharge "45651.5" {chargeExample with publicResources48008 := true} = (0,0,0,0) :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
