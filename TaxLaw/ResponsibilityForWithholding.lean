import TaxLaw.ReadingEveryParagraph
import TaxLaw.MovingAnAuditToThePartners
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure WageFunding where
  directWagePaymentAsNonemployer : Bool
  forWages : Bool
  actualNoticeOrKnowledge : Bool
  amountSuppliedCents : Nat
  requiredTaxAndInterestCents : Nat
  unpaidEmployerBalanceCents : Nat
  paidUnderRuleCents : Nat
  deriving Repr,ToJson,FromJson

def lenderOwes (w : WageFunding) :=
 if w.directWagePaymentAsNonemployer then 10000*w.requiredTaxAndInterestCents
 else if w.forWages && w.actualNoticeOrKnowledge
      then min (10000*w.unpaidEmployerBalanceCents) (2500*w.amountSuppliedCents)
 else 0
def employerCredit (w : WageFunding) := min w.paidUnderRuleCents w.unpaidEmployerBalanceCents

-- §18669(b) measures agency action from issuance and the successor's
-- payment period from mailing or delivery. These dates can differ.
structure FTBStatement where
  issued : Date
  sent : Option Date
  amountCents : Nat
  deriving Repr,ToJson,FromJson

structure SuccessorEvidence where
  disposalOfBusinessOrSubstantialAssets : Bool
  businessOrSubstantiallyAllAssets : Bool
  payerMustWithhold : Bool
  taxesInterestPenaltyDueCents : Nat
  fairValueAcquiredCents : Nat
  failedTrust : Bool
  writtenRequest : Option Date
  clearanceCertificate : Bool
  statement : Option FTBStatement
  acquired : Date
  finalAssessment : Option Date
  asOf : Date
  payments : List (Date × Nat)
  deriving Repr,ToJson,FromJson

def knownTransferDates (s : SuccessorEvidence) :=
  let past := fun (d : Date) => d.valid && d.stamp ≤ s.asOf.stamp
  s.asOf.valid && past s.acquired && s.finalAssessment.all past &&
  s.writtenRequest.all (fun d => past d && d.stamp ≤ s.acquired.stamp) &&
  s.statement.all (fun a =>
    past a.issued && s.writtenRequest.any (fun d => d.stamp ≤ a.issued.stamp) &&
    a.sent.all (fun d => past d && a.issued.stamp ≤ d.stamp)) &&
  s.payments.all (fun p => past p.1)

def assetTransfer (s : SuccessorEvidence) :=
  s.disposalOfBusinessOrSubstantialAssets && s.payerMustWithhold && knownTransferDates s

def deemedClearance (s : SuccessorEvidence) := s.writtenRequest.any fun start =>
  let limit := afterSixty start
  limit.stamp<s.asOf.stamp &&
    !(s.statement.any fun row => row.issued.stamp≤limit.stamp)
def successorCleared (s : SuccessorEvidence) := s.clearanceCertificate || deemedClearance s

/-- The amount payable under (b) and capped personal recourse under (d)
    have different statutory language. Keep both amounts visible. -/
def successorDue (s : SuccessorEvidence) : Option (Date × Nat) := do
  if !assetTransfer s || successorCleared s then none
  else if s.writtenRequest.isNone then some (s.acquired,s.taxesInterestPenaltyDueCents)
  else
    let a ← s.statement
    let d ← a.sent
    return (laterListing s.acquired (California.Statute.plusDays 30 d),
            min s.fairValueAcquiredCents a.amountCents)

def paidThrough (s : SuccessorEvidence) (d : Date) :=
  ((s.payments.filter fun p => p.1.stamp ≤ d.stamp).map Prod.snd).sum

def successorLate (s : SuccessorEvidence) := (successorDue s).any fun (d,amount) =>
  d.stamp < s.asOf.stamp && paidThrough s d < amount

-- Where part was timely paid, "amount payable" needs a separate determination.
def successorPenalty (s : SuccessorEvidence) : Option Nat := do
  let (d,amount) ← successorDue s
  if !successorLate s then some 0
  else if paidThrough s d = 0 then some (1000 * amount)
  else none

def enforcementStart (s : SuccessorEvidence) :=
  let sent := s.statement.bind (·.sent)
  let dates := (sent.map (California.Statute.plusDays 31)).toList
  (s.finalAssessment.toList ++ dates).foldl laterListing s.acquired

def failedTransfer (s : SuccessorEvidence) := s.failedTrust || successorLate s
def successorAmount (s : SuccessorEvidence) :=
  if assetTransfer s && failedTransfer s && !successorCleared s then
     min s.fairValueAcquiredCents s.taxesInterestPenaltyDueCents - paidThrough s s.asOf
  else 0
def payerStillOwes (s : SuccessorEvidence) := s.taxesInterestPenaltyDueCents - paidThrough s s.asOf

inductive ThirdPartyPayment where
  | wageLenderUS (w : WageFunding)
  | wageLenderCA (w : WageFunding)
  | successorOfPayer (s : SuccessorEvidence)
  deriving Repr,ToJson,FromJson

def thirdPartyPlan : ThirdPartyPayment → Plan AuditOutcome
 | .wageLenderUS w => ⟨"US:3505",[
    [clause w.directWagePaymentAsNonemployer False (.scaledCents (lenderOwes w))],
    [clause (¬w.directWagePaymentAsNonemployer ∧ w.forWages ∧ w.actualNoticeOrKnowledge) False (.scaledCents (lenderOwes w))],
    [clause (w.paidUnderRuleCents>0) False (.cents (employerCredit w))]]⟩
 | .wageLenderCA w => ⟨"18677",[
    [clause w.directWagePaymentAsNonemployer False (.scaledCents (lenderOwes w))],
    [clause (¬w.directWagePaymentAsNonemployer ∧ w.forWages ∧ w.actualNoticeOrKnowledge) False (.scaledCents (lenderOwes w))],
    [clause (w.paidUnderRuleCents>0) False (.cents (employerCredit w))]]⟩
 | .successorOfPayer s =>
   let transfer := assetTransfer s
   let cleared := successorCleared s
   let due := successorDue s
   let extended := successorAmount s > 0 ∧ s.businessOrSubstantiallyAllAssets
   ⟨"18669",[
    [clause (¬knownTransferDates s) False .dateOrTimeFactsNeeded,
     clause transfer cleared (.instruct "Reserve funds or property sufficient to cover withholding liabilities in trust."),
     clause (transfer ∧ ¬cleared) False (.cents (payerStillOwes s))],
    [clause (transfer ∧ s.writtenRequest.isSome) False (.deadline (s.writtenRequest.map afterSixty)),
     clause due.isSome False (.deadline (due.map Prod.fst)),
     clause due.isSome False (.cents (Int.ofNat ((due.map Prod.snd).getD 0))),
     clause (successorLate s) False (.rateBps 1000),
     clause (successorLate s) False (match successorPenalty s with
       | some amount => .scaledCents amount
       | none => .instruct "Verify the penalty base after partial timely payment.")],
    [clause transfer False (.cents (payerStillOwes s)),
     clause (transfer ∧ cleared) False (.instruct "Successor released. Payer liable for balance.")],
    [clause (transfer ∧ failedTransfer s) cleared (.cents (successorAmount s)),
     clause extended False (.deadline (some (enforcementStart s))),
     clause extended False (.instruct "Collection period begins on the reported date using events known as of the inquiry.")]]⟩

def thirdPartyMoney (direct : Bool) : WageFunding := ⟨direct,true,true,400000,145000,140000,0⟩
theorem limited_when_funded :
  lenderOwes (thirdPartyMoney true)=145000*10000 ∧
   lenderOwes (thirdPartyMoney false)=100000*10000 := by decide +kernel
theorem cap_at_fair_value (s : SuccessorEvidence) : successorAmount s≤s.fairValueAcquiredCents := by
  unfold successorAmount
  split <;> omega

def unansweredRequest : SuccessorEvidence :=
   ⟨true,true,true,350000,250000,true,some ⟨2025,7,1⟩,false,none,⟨2025,7,12⟩,none,⟨2025,9,9⟩,[]⟩
theorem clearance_is_personal :
   successorAmount unansweredRequest=0 ∧ payerStillOwes unansweredRequest=350000 := by decide +kernel

def saleWithoutRequest (day : Nat) : SuccessorEvidence :=
  { unansweredRequest with
    writtenRequest := none, failedTrust := false
    acquired := ⟨2025,7,14⟩, payments := [(⟨2025,7,day⟩,350000)] }

theorem acquisition_is_due (s : SuccessorEvidence) (t : assetTransfer s)
    (r : s.writtenRequest = none) (c : successorCleared s = false) :
    successorDue s = some (s.acquired,s.taxesInterestPenaltyDueCents) := by
  simp [successorDue,t,r,c]

theorem late_principal_does_not_erase_penalty :
    successorPenalty (saleWithoutRequest 14) = some 0 ∧
    successorPenalty (saleWithoutRequest 15) = some (35000*10000) ∧
    payerStillOwes (saleWithoutRequest 15) = 0 := by decide +kernel

def statementSentLater (day : Nat) : SuccessorEvidence :=
  { unansweredRequest with
    writtenRequest := some ⟨2025,7,10⟩, asOf := ⟨2025,9,11⟩
    statement := some ⟨⟨2025,9,day⟩,some ⟨2025,9,10⟩,350000⟩ }

theorem issuance_and_mailing_differ :
    successorDue (statementSentLater 8) = some (⟨2025,10,10⟩,250000) ∧
    successorDue (statementSentLater 9) = none := by decide +kernel

abbrev ThirdPartyPaymentOutcome := Judgments AuditOutcome
abbrev thirdPartyPaymentRule := readPlan thirdPartyPlan

theorem thirdPartyPayment_cases (k : String) (x : ThirdPartyPayment) (v : ThirdPartyPaymentOutcome) :
    resolve (thirdPartyPaymentRule k) x=some v ↔ permits (thirdPartyPaymentRule k) x v :=
  prescribed_effect (thirdPartyPaymentRule k) x v
end TaxLaw.HouseholdCreditsLaw
