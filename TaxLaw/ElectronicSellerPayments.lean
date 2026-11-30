import TaxLaw.DefaultingOnInstallments
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, FromJson, ToJson for PaymentLaw, ElectronicDocument

inductive Wire where
  | amounts (q : PaymentLaw) (wrongMethodRelieved : Bool)
  | data (q : ElectronicDocument)
  | fault (wrongMethodPenalty6479_3e : Bool) (finding : Cause)
  | channel (method : Channel)
  deriving Repr, FromJson, ToJson

inductive Responsibility where
  | inapplicable
  | notAnAuthorizedTransfer
  | statePaysDebitCharges
  | senderPaysCreditChargesToState
  | senderPaysBothWireCharges
  | mandatoryMethodRelief
  | document (authenticationSatisfied signedOriginalEvenOnPaper : Bool) (timelyTransmission : Option Bool)
  | transfer (mandatory approvedOrMandatory : Bool) (deemedPaid : Option Date)
       (regularPenaltyAndInterest : Option (Nat × Nat)) (advancePenalty : Nat)
  deriving Repr, ToJson, DecidableEq

def bankDates (b : BankDay) :=
  b.initiated.valid && b.nextBankingDay.valid && b.settled.valid &&
  b.initiated.stamp<b.nextBankingDay.stamp && b.initiated.stamp≤b.settled.stamp

def removeWrongMethod (q : PaymentLaw) : PaymentLaw :=
  { q with errors:={q.errors with wrongMethodCents:=0}, advanceWrongMethod:=0 }

def transferResult (q : PaymentLaw) : Responsibility :=
  let (required,day,eft,ordinary,prepaid) := eftResult q
  .transfer required eft day ordinary prepaid

def wireRule (k : String) : ProcedureRule Wire Responsibility
  | .amounts q waived => do
    guard (k=="6479.3" && !q.transferUsed.any (fun d => !bankDates d) &&
      q.advanceWrongMethod≤q.advance && q.errors.lateCentsExcludingDeterminations≤q.errors.taxExcludingPrepayments)
    let usingTransfer := mandatory q.who || q.who.electionApproved
    return ⟨usingTransfer,waived,.inapplicable,transferResult q,transferResult (removeWrongMethod q)⟩
  | .data q => do
    guard (k=="6479.31" && q.transmissionComplete.valid && !q.returnDue.any (fun d => !d.valid))
    let original := q.otherwiseNeedsSignature && q.filedByTaxpayerInRequiredForm
    return .onlyWhen true .inapplicable (.document q.prescribedAuthentication original
      (q.returnDue.map fun d => decide (q.transmissionComplete.stamp≤d.stamp)))
  | .fault incurred cause =>
    if k="6479.4" then some (.onlyWhen (incurred && excused cause) .inapplicable .mandatoryMethodRelief)
    else none
  | .channel c => do
    guard (k=="6479.5")
    let costs := match c with
      | .achStateDebit => Responsibility.statePaysDebitCharges
      | .achPersonCredit => .senderPaysCreditChargesToState
      | .fedwire .. => .senderPaysBothWireCharges
      | .paper => .notAnAuthorizedTransfer
    return .onlyWhen (validChannel c) .notAnAuthorizedTransfer costs

theorem wire_approval (possible approved : Bool) :
  resolve (wireRule "6479.5") (.channel (.fedwire possible approved))=some .senderPaysBothWireCharges ↔
       possible ∧ approved := by cases possible <;> cases approved <;> decide +kernel

def wrongTransfer (excusedMethod : Bool) : Wire :=
  let payer := (summerBank 25).payer
  .amounts ⟨payer,none,⟨1000000,true,false,1000000,400000,[1100]⟩,
            300000,18000,300000⟩ excusedMethod

theorem waiver_preserves_lateness :
   resolve (wireRule "6479.3") (wrongTransfer false)=
      some (.transfer true true none (some (100000,3667)) 18000) ∧
   resolve (wireRule "6479.3") (wrongTransfer true)=
      some (.transfer true true none (some (40000,3667)) 18000) := by decide +kernel

theorem electronic_obligations (k : String) (x : Wire) (v : Responsibility) :
    resolve (wireRule k) x=some v ↔ permits (wireRule k) x v :=
  prescribed_effect (wireRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
