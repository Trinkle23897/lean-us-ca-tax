import TaxLaw.ReviewEvidence
import TaxLaw.TobaccoClearance

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (TobaccoMovement priceTobaccoMovement soldTobacco)

inductive ReceivingBank where
  | reserve | incorporatedBank | trustCompany | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure TobaccoRemittance where
  movement : TobaccoMovement
  institution : ReceivingBank
  depositaryOrFederalAgent : Bool
  byTransfer : Bool
  paidToReserve : Option Date
  beforeCloseOfBusiness : Bool
  otherTreasuryAuthorization : Bool
  /-- Evidence of the effective payment date prescribed under a distinct authorization. -/
  authorizedReceiptDay : Option Date
  deriving Repr, ToJson, FromJson

def permissibleBank (q : TobaccoRemittance) :=
  q.institution == .reserve || (q.depositaryOrFederalAgent && q.institution != .other)

-- Direct section 5703(c) receipt and a taxpayer's transfer through an
-- intermediary are different. For domestic manufacturers' EFT, payment
-- is dated by Federal Reserve receipt, regardless of which bank initiated it.
def domesticTransfer (q : TobaccoRemittance) :=
  q.byTransfer && !q.movement.imported && !q.movement.fromPR &&
    (q.movement.role == .maker || q.movement.role == .paperTubeMaker)

def effectiveReceipt (q : TobaccoRemittance) : Option Date := do
  if domesticTransfer q then
    let d ← q.paidToReserve
    guard d.valid
    return d
  guard (permissibleBank q && q.otherTreasuryAuthorization)
  let d ← q.authorizedReceiptDay
  guard d.valid
  return d

def timelyTobaccoPayment (q : TobaccoRemittance) : Option Bool := do
  let bill ← priceTobaccoMovement q.movement
  let due ← bill.due
  if bill.eft && !q.byTransfer then return false
  let day ← effectiveReceipt q
  return day.stamp < due.stamp || (day.stamp == due.stamp && (!q.byTransfer || q.beforeCloseOfBusiness))

def paymentDisposition (q : TobaccoRemittance) : List (Norm Effect) :=
  let bill := priceTobaccoMovement q.movement
  let deadline := bill.bind (·.due)
  let eft := bill.any (·.eft)
  let receipt := effectiveReceipt q
  let checked := timelyTobaccoPayment q
  let permitted := permissibleBank q
  [clause permitted False (.right "Secretary may authorize this institution to receive chapter 52 tax."),
   clause (!permitted) False (.barred "Direct designation of this institution under section 5703(c)."),
   clause True False (.duty "Secretary prescribes when and under what conditions authorized receipt counts as payment."),
   clause bill.isNone False (.missing "Reconciled 2025 removal and tax assessment."),
   clause deadline.isSome False (.date (deadline.getD q.movement.eventDay)),
   clause (deadline.isSome && eft) False (.duty "Remit by electronic funds transfer."),
   clause (deadline.isSome && domesticTransfer q) False (.duty "Record transfer on Form 5000.24 and retain the transfer record."),
   clause receipt.isSome False (.date (receipt.getD q.movement.eventDay)),
   clause (deadline.isSome && checked.isNone) False
      (.missing "Federal Reserve receipt or a payment date established under another applicable Treasury authorization."),
   clause checked.isSome False (.finding "Payment method and receipt time timely" (checked == some true))]

def paymentExample : TobaccoRemittance :=
  ⟨soldTobacco,.incorporatedBank,true,true,some ⟨2025,9,29⟩,true,false,none⟩
def tobaccoBank : Rule := rule paymentDisposition paymentExample

theorem receipt_at_close_and_missing_transfer :
    timelyTobaccoPayment paymentExample = some true ∧
    timelyTobaccoPayment {paymentExample with beforeCloseOfBusiness := false} = some false ∧
    timelyTobaccoPayment {paymentExample with paidToReserve := none, authorizedReceiptDay := some ⟨2025,9,28⟩} = none ∧
    permissibleBank {paymentExample with depositaryOrFederalAgent := false} = false ∧
    timelyTobaccoPayment {paymentExample with paidToReserve := some ⟨2025,9,30⟩} = some false :=
  by decide +kernel
end TaxLaw.ReviewCorporate
