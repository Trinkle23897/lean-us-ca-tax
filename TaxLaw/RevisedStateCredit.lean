import TaxLaw.OtherState
import California.Examples

namespace TaxLaw.Reciprocal
open Lean SourceReading
open California (Date)

structure Recovery where
  initial : Nat
  finalCredit : Nat
  repaidOrCredited : Nat
  noticeAndDemand : Bool

def report (c : Recovery) := c.initial > 0 && c.repaidOrCredited > 0
def principal (c : Recovery) := if report c then c.initial - c.finalCredit else 0
def reportNow : Article "CA:18007" := ⟨direct report (fun _ => "reportImmediatelyToFTB")⟩
def due : Article "CA:18008" := ⟨direct (fun x => report x && x.noticeAndDemand) principal⟩

theorem noChange (r : Recovery) (s : r.initial = r.finalCredit) :
    principal r = 0 := by simp [principal,s]

theorem revised_balance (r : Recovery) (t : report r) (n : r.finalCredit ≤ r.initial) :
    r.finalCredit+principal r = r.initial := by simp [principal,t]; omega

structure Subsequent where
  refundedFromAmountPaid : Nat
  creditAllowedOn : Date
  noticeAndDemandReceived : Bool
  paymentDateForInterest : Date
  deriving Repr, ToJson, FromJson

structure Comparison where
  income : Personal.Input
  overlap : Overlap
  /-- For one taxpayer share and jurisdiction, tax on same
      transaction, attachments, no duplicates or special liability.
      Other-state net payment verified independently of withholding.
      For a recovery, only the credited tax changed; no deduction,
      PTE credit, income, election or additional liability change. -/
  allQualifyingDataAndSubsequentEventsChecked : Bool
  later : Option Subsequent
  deriving Repr, FromJson, ToJson

structure Revision where
  amendedCredit : Nat
  reportNow : Bool
  taxReversed : Nat
  payableOnDemandNow : Nat
  interestAtPaymentCents : Nat
  deriving Repr, ToJson, DecidableEq

structure Answer where
  eligible : Bool
  ownerShare : Nat
  initialCredit : Nat
  revised : Option Revision
  owner : Personal.Output
  deriving Repr, ToJson

def add (x : Personal.Input) (c : Overlap) (applyCredit : Bool) :=
  let f := x.base.california
  let claims := {f.claims with otherState := if applyCredit then [item c] else []}
  {x with base := {x.base with california := {f with claims}}}

def summarize (o : Personal.Output) := o.california.creditsUsed.otherState.toNat

def allowance (x : Comparison) : Except String Answer := do
  let t := x.income
  let c := x.overlap
  let f := t.base.california
  let here ← match f.residence with
    | .partYear _ => throw "Separate both residency periods and tests"
    | .resident => pure true
    | .nonresident _ => pure false
  if !x.allQualifyingDataAndSubsequentEventsChecked || !recognized c.authority ||
      !reasonable c.tax || c.adjustedIncomeTaxedThere == 0 || t.child.isSome ||
      !f.claims.otherState.isEmpty || f.otherTax34 > 0 then
    throw "Review state, type of tax, credit share, other-state AGI, and double-taxed amounts"
  let ok := isCovered here c
  let old ← Personal.calculate (add t c ok)
  let prior := summarize old
  let o := paid c.tax
  let some a := x.later | return ⟨ok,o,prior,none,old⟩
  let pay := a.paymentDateForInterest
  if a.refundedFromAmountPaid > c.tax.paidNetOfAllCredits ||
      !interval a.creditAllowedOn pay || a.creditAllowedOn.year != 2026 ||
      f.claims.pte > 0 || old.california.creditsUsed.pte > 0 then
    throw "Review amount repaid, revised credit order and applicable dates"
  let after := {c with tax := {c.tax with
    paidNetOfAllCredits := c.tax.paidNetOfAllCredits-a.refundedFromAmountPaid}}
  let now ← Personal.calculate (add t after ok)
  let recalc := summarize now
  let event := Recovery.mk prior recalc a.refundedFromAmountPaid a.noticeAndDemandReceived
  let charge := principal event
  if old.netTax+charge != now.netTax then throw "Review interactions on revised return"
  let status : Revision := ⟨recalc,report event,charge,if event.noticeAndDemand then charge else 0,
    chargeOnReversal charge a.creditAllowedOn pay⟩
  return ⟨ok,o,prior,some status,now⟩

def wages (state : String) (here : Bool := true) (payment := 1800) : Comparison :=
  let h := {California.Examples.worker with wages := 120000}
  let t := ResidencyFlow.blank h (if here then .resident else .nonresident ⟨60000,0⟩)
  let c : StateFacts := ⟨state,!here,here,false,false,false,false,false,false,false⟩
  let a : Payment := ⟨.individual,.netIncome,payment,1,1⟩
  ⟨t,⟨c,a,60000,60000,if here then 60000 else 120000⟩,true,none⟩

def amended (payment : Nat) : Comparison :=
  {wages "NY" true payment with later := some ⟨500,⟨2026,4,15⟩,true,⟨2026,7,15⟩⟩}

theorem indiana_oregon :
    isCovered true (wages "IN").overlap = true ∧
    isCovered false (wages "IN" false).overlap = false ∧
    isCovered true (wages "OR").overlap = false ∧
    isCovered false (wages "OR" false).overlap = true := by decide +kernel

end TaxLaw.Reciprocal
