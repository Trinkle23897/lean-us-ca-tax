import TaxLaw.ReturnExcess
import TaxLaw.PreferredExciseDebts

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

def publicationClauses (action : String) (before : Bool) (made : Bool) (subjectCents : Nat) :=
  let days := ExciseReimbursement.publicDays subjectCents
  let whenAvailable := if before then " before " else " after "
  [clause (made && days > 0) False (Effect.instruction
      ("Make the " ++ action ++ " public for at least ten days" ++ whenAvailable ++ "the determination takes effect.")),
   clause (made && days > 0) False (.days days)]

structure IllegalAmount where
  byFiler : Bool
  determinedBy : Option Agency
  taxPenaltyOrInterest : Bool
  illegal : Bool
  foundByDepartment : Bool
  determinedCents : Nat
  requiredCents : Nat
  deriving Repr, ToJson, FromJson
def cancellationAgency (src : String) : Agency :=
  if src == "11596" || src == "32440" then .board else .department
def illegalDetermination (src : String) (q : IllegalAmount) :=
  q.illegal && (["30421","50151"].contains src || q.byFiler || q.determinedBy == some (cancellationAgency src)) &&
   (src != "8191" || q.foundByDepartment) && (src != "11596" || q.taxPenaltyOrInterest)
def cancellationRows (src : String) (recordIllegal : Bool) (q : IllegalAmount) : Plan Effect :=
  let agency := agencyName (cancellationAgency src)
  let active := illegalDetermination src q
  let excess := q.determinedCents - q.requiredCents
  let direction := [
    clause (active && recordIllegal) False (Effect.instruction ("Enter the illegality in the " ++ agency ++ " records.")),
    clause active False (.instruction ("The " ++ agency ++ " shall certify the excess and identify the person assessed.")),
    clause active False (.cents excess),
    clause (active && src != "60581") False (.instruction
       ("Authorize cancellation in the records of the " ++ agency ++ if src == "8191" then " and Controller." else "."))]
  let action := if src == "32440" then "cancellation"
                else if src == "11596" then "proposed determination" else "determination"
  let days := publicationClauses action (src == "11596") active excess
  ⟨src,if ["46551","50151","55281","60581"].contains src then [direction,days] else [direction ++ days]⟩
theorem authority_and_publication_threshold :
    let x : IllegalAmount := ⟨false,some .board,true,true,false,6000000,1000000⟩
    illegalDetermination "11596" x ∧ illegalDetermination "8191" x = false ∧
    ExciseReimbursement.publicDays (x.determinedCents-x.requiredCents) = 0 ∧
    ExciseReimbursement.publicDays (x.determinedCents+1-x.requiredCents) = 10 := by decide +kernel

inductive RefundRecipient where
  | electricConsumerToState | electricConsumerToUtility | telephoneUserToSupplier
  | prepaidConsumerToSeller | useTaxToRetailer | userToVendor | hazardousWasteToFacility | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure CustomerOverpayment where
  channel : RefundRecipient
  amountCents : Nat
  requiredCollector : Bool
  paidToDepartment : Bool
  noncollectionEstablished : Bool
  returnToPayerEstablished : Bool
  receiptUnder : Option String
  deriving Repr, ToJson, FromJson
def collectorMayRecover (q : CustomerOverpayment) :=
  q.requiredCollector && q.paidToDepartment && (q.noncollectionEstablished || q.returnToPayerEstablished)
def consumerRows (src : String) (q : CustomerOverpayment) :=
  let positive := q.amountCents > 0
  let covered := positive && q.requiredCollector
  let through := covered && (match src with
    | "40111" => q.channel == .electricConsumerToUtility
    | "41100" => q.channel == .telephoneUserToSupplier || q.channel == .prepaidConsumerToSeller
    | "43452" => q.channel == .hazardousWasteToFacility
    | _ => false)
  let canSwitch := through && collectorMayRecover q
  let direct := positive && src == "40111" && q.channel == .electricConsumerToState
  let receipt := covered && ((src == "6901" && q.channel == .useTaxToRetailer && q.receiptUnder == some "6201") ||
    (src == "9151" && q.channel == .userToVendor && q.receiptUnder == some "8732"))
  let customer := if src == "40111" then "consumer" else if src == "41100" then "service user"
     else if src == "43452" then "person submitting the waste" else "purchaser or user"
  let supplier := if src == "40111" then "electric utility" else if src == "41100" then "service supplier"
     else "hazardous waste facility"
  let fromState := [clause direct False (Effect.instruction "State must credit or refund the consumer."),
                    clause direct False (.cents q.amountCents)]
  let customerClaim := [
    clause (through || receipt) canSwitch (Effect.instruction
       ((if src == "40111" then "State must refund the " else "State must credit or refund the ") ++ customer ++ ".")),
    clause (through || receipt) canSwitch (.cents q.amountCents),
    clause (through && q.channel == .prepaidConsumerToSeller) False
       (.review "Section 41100 names service users and suppliers as recipients. Verify their identity for this prepaid sale.")]
  let collectorClaim := [clause canSwitch False (Effect.instruction ("State may credit or refund the " ++ supplier ++ ".")),
                         clause canSwitch False (.cents q.amountCents)]
  if src == "40111" then [fromState,customerClaim,collectorClaim]
  else [customerClaim ++ collectorClaim]

inductive OverpaymentFinding where
  | duplicate | erroneousCollection | illegalCollection | erroneousComputation | illegalComputation | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive RefundBasis where
  | ordinary | unnecessary6480 | settlement7093x5 | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure LedgerReview where
  findingBy : Option Agency
  -- Amount to which this agency determination relates, before offset.
  -- A consumer determination can be separate from the collector's ledger.
  determinationCents : Nat
  reason : OverpaymentFinding
  basis : RefundBasis
  excess : ExciseReimbursement.Reimburse
  customer : CustomerOverpayment
  deriving Repr, ToJson, FromJson
def creditAgency (src : String) : Agency :=
  if src == "11551" || src == "32401" then .board else .department
def certifyCredit (src : String) (q : LedgerReview) :=
  let excessPaid := q.excess.paid > q.excess.legallyRequired
  q.findingBy == some (creditAgency src) &&
    (if ["30361","60521","8126","9151"].contains src then excessPaid else q.reason != .other)
def debtorBalance (src : String) (payableOnly : Bool) (q : LedgerReview) :=
  let future := src == "60521" || src == "9151"
  ExciseReimbursement.overpaid payableOnly future q.excess
def excessLedgerRows (src : String) (payableOnly : Bool) (q : LedgerReview) : Plan Effect :=
  let cert := certifyCredit src q
  let agency := agencyName (creditAgency src)
  let sane := q.excess.otherPayable ≤ q.excess.otherDue
  let fuel := src == "8126"
  let sales := src == "6901"
  let assigns := src == "60521" || src == "9151"
  let a := debtorBalance src payableOnly q
  let reason := q.basis != .other && (a.certified > 0 || q.basis == .settlement7093x5)
  let eligible := cert && !fuel && sane && (!sales || reason)
  let first := [
    clause cert False (Effect.instruction ("The " ++ agency ++ " must record the finding and certify the excess and person who paid or was charged.")),
    clause cert False (.cents a.certified),
    clause (cert && fuel) False (.instruction "Certify the amount to the Controller for credit or refund."),
    clause (cert && !fuel && !sane) False (.review "Amounts currently payable must be included in total due."),
    clause eligible False (.instruction (if payableOnly then "First offset due and payable liabilities under this part."
                                           else "First offset liabilities currently due under this part.")),
    clause eligible False (.cents a.nowCredit),
    clause (eligible && a.availableAgainstFuture > 0) False (.instruction "Authorized deduction against future liability under this part."),
    clause (eligible && a.availableAgainstFuture > 0) False (.cents a.availableAgainstFuture),
    clause (eligible && a.cashRefund > 0) False (.instruction
       ("Refund the balance to the payer, successor, administrator, executor" ++ if assigns then " or assign." else ".")),
    clause (eligible && a.cashRefund > 0) False (.cents a.cashRefund)]
  let action := if src == "11551" then "proposed determination" else "determination"
  let days := publicationClauses action (src == "11551") (q.findingBy == some (creditAgency src)) q.determinationCents
  let consumer := consumerRows src q.customer
  let rows := if sales then
      [first, directRow (eligible && q.basis == .ordinary) "Tax, interest or penalty unnecessary.",
       directRow (eligible && q.basis == .unnecessary6480) "Unnecessary Article 1.5 sales tax prepayment, interest or penalty.",
       directRow (eligible && q.basis == .settlement7093x5) "Approved §7093.5 settlement.",
       consumer.flatten ++ days]
    else if src == "40111" || src == "41100" then [first ++ days] ++ consumer
    else if src == "9151" then [first] ++ consumer ++ [days]
    else if ["46501","50139","55221","60521"].contains src then [first,days]
    else [first ++ days]
  ⟨src,rows⟩
def ledgerExample : LedgerReview :=
  ⟨some .department,300,.duplicate,.ordinary,⟨800,500,240,100,true⟩,⟨.other,0,false,false,false,false,none⟩⟩
theorem ledger_offsets :
    (debtorBalance "60521" true ledgerExample).availableAgainstFuture = 200 ∧
    (debtorBalance "41100" true ledgerExample).cashRefund = 200 ∧
    (debtorBalance "55221" false ledgerExample).cashRefund = 60 := by decide +kernel
theorem agency_payment_is_needed (q : CustomerOverpayment) (h : q.paidToDepartment = false) :
    collectorMayRecover q = false := by simp [collectorMayRecover,h]
end TaxLaw.StateProcedureLaw
