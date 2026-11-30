import TaxLaw.FranchiseOverpaymentInterest
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive DepositType where
  | designated | amnestyProtectiveClaim | preAmendmentAdvance | cashBond | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure UnappliedReceipt where
  kind : DepositType
  received : Date
  beforeFinalAfterFilingOnSameDay : Bool
  amountCents : Nat
  existingDueSameYearCents : Nat
  prescribedMethod : Bool
  identifiedCashBondOn : Option Date
  -- Taxpayer may override the order of application, but not the
  -- last-in, first-out order of return.
  priority : Option Nat
  deriving Repr, ToJson, FromJson
structure DisputedTaxBasis where
  estimatedMaximumCents : Nat
  specifiedCalculationAndBasis : Bool
  reasonableMethod : Bool
  incomeGainLossDeductionOrCredit : Bool
  reasonablePosition : Bool
  reasonablyBelievesAgencyHasReasonableChallenge : Bool
  firstNpaWithReview : Option (Date × Nat)
  copiedFirstNpa : Bool
  identifiedInWritingOn : Option Date
  amountAttributedToOtherDepositsCents : Nat
  -- For a partly disputable deposit, this traces how much of the
  -- distributable principal attributable to the dispute remains
  -- held or has been applied to the tax.
  disputedAmountUsedOrHeldCents : Option Nat
  deriving Repr, ToJson, FromJson
structure TaxPaymentDesignation where
  writtenSpecificationToFTB : Date
  purposes : List Nat
  deriving Repr, ToJson, FromJson
-- One application event followed by a written request for unused funds.
-- Receipts for the same year are ordered by effective deposit date.
structure DepositAccount where
  part : Nat
  filed : Date
  asOf : Date
  finalAssessment : Option Date
  deposited : List UnappliedReceipt
  selected : Nat
  usedForFinalTaxCents : Nat
  appliedOn : Option Date
  requestedReturnInWritingCents : Nat
  collectionJeopardyDetermined : Bool
  paymentFor : Nat
  writtenDesignationForSelected : Option TaxPaymentDesignation
  disputed : DisputedTaxBasis
  checkDate : Option Date
  interestStopsOn : Option Date
  deriving Repr, ToJson, FromJson
def effectiveTaxDeposit (q : DepositAccount) (x : UnappliedReceipt) : Option Date := do
  guard (x.prescribedMethod && x.received.valid && q.filed.valid &&
     q.asOf.valid && q.asOf.stamp ≥ 20051007 && (q.part == 10 || q.part == 11) &&
     (q.filed.stamp < x.received.stamp || (q.filed == x.received && x.beforeFinalAfterFilingOnSameDay)))
  let original := x.received.stamp < 20051007
  let d ← match x.kind with
    | .designated => if !original then some x.received else none
    | .amnestyProtectiveClaim | .preAmendmentAdvance =>
      if original && q.finalAssessment.all (fun a => a.stamp ≥ 20051007) then some x.received else none
    | .cashBond => if original then x.identifiedCashBondOn.filter (fun d => d.stamp ≥ 20051007) else none
    | .other => none
  guard (d.valid && d.stamp ≤ q.asOf.stamp && q.finalAssessment.all (fun a => a.valid &&
     (d.stamp < a.stamp || (a == d && x.beforeFinalAfterFilingOnSameDay))))
  return d
def receiptPrincipal (x : UnappliedReceipt) := x.amountCents-x.existingDueSameYearCents
def orderedToPayBefore (a b : UnappliedReceipt × Nat) :=
  match a.1.priority,b.1.priority with
  | some i,some j => i < j || (i == j && a.2 < b.2)
  | some _,none => true
  | none,some _ => false
  | none,none => decide (a.2 < b.2)
def depositUsed (q : DepositAccount) (selected : UnappliedReceipt × Nat) : Nat :=
  let earlier := q.deposited.zipIdx.filter (fun entry => orderedToPayBefore entry selected)
  let before := (earlier.map (fun e => receiptPrincipal e.1)).sum
  min (receiptPrincipal selected.1) (q.usedForFinalTaxCents-before)
def depositFree (q : DepositAccount) (entry : UnappliedReceipt × Nat) :=
  receiptPrincipal entry.1-depositUsed q entry
def depositReturn (q : DepositAccount) (entry : UnappliedReceipt × Nat) : Nat :=
  let after := (q.deposited.zipIdx.filter (fun e => entry.2 < e.2)).map (depositFree q)
  if q.collectionJeopardyDetermined then 0
  else min (depositFree q entry) (q.requestedReturnInWritingCents-after.sum)
theorem each_deposit_stays_whole (q : DepositAccount) (entry : UnappliedReceipt × Nat) :
    depositUsed q entry + depositReturn q entry + (depositFree q entry-depositReturn q entry) =
      receiptPrincipal entry.1 := by
  have a : depositUsed q entry ≤ receiptPrincipal entry.1 := Nat.min_le_left ..
  have b : depositReturn q entry ≤ depositFree q entry := by
    unfold depositReturn
    split
    · exact Nat.zero_le _
    · exact Nat.min_le_left ..
  simp only [depositFree] at b ⊢
  omega
def selectedDeposit (q : DepositAccount) : Option (UnappliedReceipt × Date) := do
  let dates ← q.deposited.mapM (effectiveTaxDeposit q)
  let started ← dates[q.selected]?
  let receipt ← q.deposited[q.selected]?
  guard (receiptPrincipal receipt > 0 && (dates.zip dates.tail).all (fun (a,b) => a.stamp ≤ b.stamp) &&
    q.usedForFinalTaxCents ≤ (q.deposited.map receiptPrincipal).sum &&
    (q.usedForFinalTaxCents == 0 || q.appliedOn.any (fun a => a.valid && a.stamp ≤ q.asOf.stamp &&
       q.finalAssessment.any (fun f => f.stamp ≤ a.stamp))))
  return (receipt,started)
def specifiedAsPayment (q : DepositAccount) (started : Date) : Option Date := do
  guard ([19306,19335,19384].contains q.paymentFor)
  let written ← q.writtenDesignationForSelected
  let day := written.writtenSpecificationToFTB
  guard (day.valid && started.stamp ≤ day.stamp && day.stamp ≤ q.asOf.stamp &&
    written.purposes.contains q.paymentFor)
  return day
def earlierPayment (a b : Option Date) : Option Date :=
  match a,b with
  | some x,some y => some (earlierDay x y)
  | some _,none => a
  | none,_ => b

def designatedDeposit (day amount : Nat) : UnappliedReceipt :=
  ⟨.designated,⟨2026,5,day⟩,false,amount,0,true,none,none⟩
def depositedWithFTB : DepositAccount :=
  ⟨10,⟨2026,4,7⟩,⟨2026,6,2⟩,some ⟨2026,5,29⟩,
   [designatedDeposit 4 10000,designatedDeposit 18 3000,designatedDeposit 26 6000],2,
   9000,some ⟨2026,5,29⟩,7000,false,19306,none,
   ⟨5000,true,true,true,true,true,some (⟨2026,4,20⟩,19000),true,some ⟨2026,5,26⟩,13000,none⟩,
   some ⟨2026,6,2⟩,some ⟨2026,6,1⟩⟩
theorem allocation_and_override :
    let q := depositedWithFTB
    let custom := {q with deposited :=
       [designatedDeposit 4 10000,designatedDeposit 18 3000,{designatedDeposit 26 6000 with priority := some 1}]}
    q.deposited.zipIdx.map (depositUsed q) = [9000,0,0] ∧
    q.deposited.zipIdx.map (depositReturn q) = [0,1000,6000] ∧
    custom.deposited.zipIdx.map (depositUsed custom) = [3000,0,6000] ∧
    custom.deposited.zipIdx.map (depositReturn custom) = [4000,3000,0] ∧
    depositReturn {q with collectionJeopardyDetermined := true} (designatedDeposit 26 6000,2) = 0 :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
