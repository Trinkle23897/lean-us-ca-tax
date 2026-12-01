import TaxLaw.ReviewEvidence
import TaxLaw.AccrualAcrossTaxPeriods

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (InterestItem corporateTierRefund creditRange accrueTaxItem onCreditSide)

inductive PaymentForInterest where
  | ordinary | estimated6012 | recipientWages | recipientChapter3Or4
  | employerPayroll | quarterlyFuta (annualReturnDue : Date)
  | appliedToNextYear
  deriving Repr, ToJson, FromJson, DecidableEq

structure InterestPayment where
  source : PaymentForInterest
  actual : Date
  taxableYearClose : Date
  paymentDueWithoutExtension : Date
  deriving Repr, ToJson, FromJson

-- Section 6611(d) omits only 6513(c). Keep the recipient rules in
-- 6513(b) separate from the employer's payment, even for the same wages.
def interestPaidOn (p : InterestPayment) (unextended6012 : Date) : Option Date := do
  guard (p.actual.valid && unextended6012.valid && p.taxableYearClose.valid && p.paymentDueWithoutExtension.valid)
  match p.source with
  | .ordinary | .employerPayroll => return Remedy.laterDate p.actual p.paymentDueWithoutExtension
  | .recipientWages => return {Procedure.months p.taxableYearClose 4 with day := 15}
  | .estimated6012 | .recipientChapter3Or4 => return unextended6012
  | .quarterlyFuta due =>
    guard due.valid
    return Remedy.laterDate due p.actual
  | .appliedToNextYear => none

/-- Each snapshot is cumulative as of receipt. Field identifiers designate only
    items necessary for mathematical verification on the applicable form. -/
structure InterestReturn where
  received : Date
  permittedForm : Bool
  namePresent : Bool
  addressPresent : Bool
  taxpayerNumberPresent : Bool
  allRequiredSignatures : Bool
  onForm : List Nat
  onRequiredAttachments : List Nat
  deriving Repr, ToJson, FromJson

def processible (required : List Nat) (s : InterestReturn) :=
  s.permittedForm && s.namePresent && s.addressPresent && s.taxpayerNumberPresent &&
    s.allRequiredSignatures &&
    required.all (fun n => s.onForm.contains n || s.onRequiredAttachments.contains n)

structure ReturnHistory where
  requiredForMath : List Nat
  receipts : List InterestReturn
  deriving Repr, ToJson, FromJson

def firstProcessible (h : ReturnHistory) : Option Date :=
  h.receipts.foldl (fun earliest s =>
    if s.received.valid && processible h.requiredForMath s then
      some (Procedure.earlier s.received earliest) else earliest) none

structure OverpaymentClaim where
  interest : InterestItem
  payment : InterestPayment
  original : Option ReturnHistory
  amended : Option ReturnHistory
  deriving Repr, ToJson, FromJson

def availableHistory (asOf : Date) (h : ReturnHistory) : Bool :=
  h.receipts.all (fun s => s.received.valid && s.received.stamp ≤ asOf.stamp)

def effectiveInterestDates (q : OverpaymentClaim) : Option InterestItem := do
  let x := q.interest
  let paid ← interestPaidOn q.payment x.unextendedDueOrStampLiability
  let history ← q.original
  guard (onCreditSide x && x.unextendedDueOrStampLiability.stamp ≤ x.returnDueWithExtensions.stamp &&
    availableHistory x.settled history && q.amended.all (availableHistory x.settled))
  let filed ← firstProcessible history
  let claim ← match q.amended with
    | some amendment => (firstProcessible amendment).map some
    | none => some x.refundClaim
  return {x with
    overpaidOn := some paid
    processibleFiled := some filed
    refundClaim := claim
    withholdForeign := q.payment.source == .recipientChapter3Or4}

def overpaymentInterest (q : OverpaymentClaim) : List (Norm Effect) :=
  let p := q.payment
  let paid := interestPaidOn p q.interest.unextendedDueOrStampLiability
  let filed := q.original.bind firstProcessible
  let known := q.original.any (availableHistory q.interest.settled)
  let next := p.source == .appliedToNextYear
  let bill := (effectiveInterestDates q).bind accrueTaxItem
  [clause (p.source == .employerPayroll) False (.barred "April 15 deeming under section 6513(c) for overpayment interest."),
   clause next False (.barred "Claiming the applied credit for the year in which the overpayment arose."),
   clause next False (.duty "Treat the credit as an income tax payment for the next taxable year."),
   clause paid.isSome False (.date (paid.getD p.actual)),
   clause (!known) next (.missing "Permitted return and dated history of identities, signatures and required mathematical data."),
   clause (known && filed.isNone) next (.barred "Payment of interest while the return remains unprocessible under section 6611(g)."),
   clause (known && filed.isSome) False (.date (filed.getD p.actual)),
   clause (known && filed.isSome && bill.isNone) next
     (.missing "Valid payment, claim, credit or refund endpoints and rate periods for this overpayment tranche."),
   clause bill.isSome False (.units "interest-bearing days" ((bill.map (·.effectiveDays)).getD 0)),
   clause bill.isSome False (.cents ((bill.map (·.cents)).getD 0))]

def completePacket : InterestReturn := ⟨⟨2026,4,1⟩,true,true,true,true,true,[1],[2]⟩
def gradualFiling : ReturnHistory :=
  ⟨[1,2],[{completePacket with received := ⟨2026,3,2⟩, onRequiredAttachments := []},completePacket]⟩
def employerPayment : InterestPayment :=
  ⟨.employerPayroll,⟨2025,10,1⟩,⟨2025,9,30⟩,⟨2025,10,31⟩⟩
def completedClaim : OverpaymentClaim :=
  ⟨corporateTierRefund,⟨.estimated6012,⟨2025,12,15⟩,⟨2025,12,31⟩,⟨2026,4,15⟩⟩,some gradualFiling,none⟩

def datedOverpayment : Rule := rule overpaymentInterest completedClaim

theorem employer_and_recipient_dates :
    let april : Date := ⟨2026,4,15⟩
    let p := employerPayment
    interestPaidOn p april = some ⟨2025,10,31⟩ ∧
    interestPaidOn {p with source := .recipientWages} april = some ⟨2026,1,15⟩ ∧
    interestPaidOn {p with source := .recipientChapter3Or4} april = some april ∧
    interestPaidOn {p with source := .quarterlyFuta ⟨2026,1,31⟩} april = some ⟨2026,1,31⟩ ∧
    interestPaidOn {p with source := .appliedToNextYear} april = none := by decide +kernel

theorem absent_signature_fails (required : List Nat) (s : InterestReturn)
    (h : s.allRequiredSignatures = false) : processible required s = false := by simp [processible, h]

theorem attachments_and_interest :
    processible [1,2] {completePacket with permittedForm := false} = false ∧
    processible [1,2] {completePacket with taxpayerNumberPresent := false} = false ∧
    processible [1,2] {completePacket with addressPresent := false} = false ∧
    processible [1,2,3] completePacket = false ∧
    firstProcessible gradualFiling = some ⟨2026,4,1⟩ ∧
    ((effectiveInterestDates completedClaim).bind accrueTaxItem).map (·.cents) = some 1000 ∧
    (effectiveInterestDates {completedClaim with original := none}).isNone := by decide +kernel

def daysAfterCompletion (completed refund : Date) (foreign : Bool) : Option Nat := do
  let x ← effectiveInterestDates {completedClaim with
    original := some ⟨[1,2],[{completePacket with received := completed}]⟩
    payment := {completedClaim.payment with source := if foreign then .recipientChapter3Or4 else .estimated6012}
    interest := {completedClaim.interest with purpose := .originalRefund, settled := refund}}
  let (first,last) ← creditRange x
  return last-first

theorem refund_lag_and_late_filing :
    daysAfterCompletion ⟨2026,4,1⟩ ⟨2026,5,30⟩ false = some 0 ∧
    daysAfterCompletion ⟨2026,4,1⟩ ⟨2026,5,31⟩ false = some 46 ∧
    daysAfterCompletion ⟨2026,4,1⟩ ⟨2026,5,31⟩ true = some 0 ∧
    daysAfterCompletion ⟨2026,10,16⟩ ⟨2026,12,1⟩ false = some 46 :=
  by decide +kernel

end TaxLaw.ReviewCorporate
