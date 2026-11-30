import TaxLaw.PersonalPaymentRoute
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Returns
structure PaidUse where
  original : Buyer
  /-- None elects §6452.1. Otherwise the verified CDTFA payment must
      cover the itemized liability exactly. No partial payments here. -/
  paidSeparatelyCents : Option Nat
  deriving Repr, ToJson, FromJson

def postReturn (x : PaidUse) (r : WithUse) : Posting :=
  let a := r.applied
  accountFor r.filing.owner.federal.line.netTax r.filing.owner.california.netTax
    (a.toUse+a.toIncome+a.refund) (a.toIncome+a.incomeDue) r.useOnReturn
    r.actualOutstandingCents x.paidSeparatelyCents.isNone

def validChoice (x : PaidUse) (r : WithUse) :=
  x.paidSeparatelyCents.isNone ||
    (!x.original.tableForSmall && x.paidSeparatelyCents == some r.actualOutstandingCents)

def eitherPayment (x : PaidUse) : Option Posting :=
  (calculateUse x.original).toOption.bind fun r =>
    if validChoice x r then some (postReturn x r) else none

theorem recorded_payment (x : PaidUse) (v : Posting) :
  eitherPayment x=some v ↔ ∃ r, calculateUse x.original = .ok r ∧
    (x.paidSeparatelyCents=none ∨
      (x.original.tableForSmall=false ∧ x.paidSeparatelyCents=some r.actualOutstandingCents)) ∧
    v=postReturn x r := by
  unfold eitherPayment
  cases calculateUse x.original <;> simp [validChoice,Except.toOption] <;> grind

def separatePayment : PaidUse := ⟨buyer false,some 8775⟩
def electedPayment : PaidUse := ⟨buyer true,none⟩
def showPayment (x : PaidUse) := (eitherPayment x).map fun r =>
  (r.federalNet+r.californiaIncomeNet,r.recordedOn91,r.form540.incomeDue,r.separateCDTFACents)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem paid_direct_or_table :
    showPayment separatePayment = some (18511,.paidDirect,0,8775) ∧
    showPayment electedPayment = some (18511,.positive 11,11,0) ∧
    showPayment ⟨buyer false,some 8774⟩=none := by decide +kernel
end TaxLaw.ReturnsAndCollectionLaw
