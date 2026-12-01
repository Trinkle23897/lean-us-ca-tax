import TaxLaw.CheckCaliforniaCalendarPowers
import TaxLaw.BusinessDays

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

inductive CollectionEvent where
  | levy | lien | otherEnforcement | voluntary
  deriving Repr, DecidableEq, ToJson, FromJson

structure CompulsoryPayment where
  account : Account
  method : CollectionEvent
  /-- For the same principal, penalty and interest claimed. -/
  collectedCents : Nat
  lawfullyOwedCents : Nat
  overpaymentDay : Date
  refundClaimFiled : Option Date
  legalHolidays : List Date
  deriving Repr, ToJson, FromJson

structure CompulsoryRefund where
  lastFilingDate : Date
  mustApproveCentsDespiteOrdinaryLimit : Nat
  deriving Repr, DecidableEq, ToJson

def compelled (p : Account) (x : CompulsoryPayment) : Bool :=
  x.account == p && x.method != .voluntary && x.collectedCents > x.lawfullyOwedCents

def compulsoryRun (p : Account) (x : CompulsoryPayment) : Outcome CompulsoryRefund :=
  if !compelled p x then .outside
  else if !x.overpaymentDay.valid || x.refundClaimFiled.any (fun f => !f.valid) then
    .needs "Dates of overpayment and claim, if filed"
  else match Returns.following (Procedure.months x.overpaymentDay 36) x.legalHolidays with
    | none => .needs "Verified business day at the three-year deadline"
    | some last =>
      let timely := x.refundClaimFiled.any (fun f => x.overpaymentDay.stamp ≤ f.stamp && f.stamp ≤ last.stamp)
      .ordinary ⟨last,if timely then x.collectedCents - x.lawfullyOwedCents else 0⟩

def compulsoryLaw (p : Account) (x : CompulsoryPayment) (y : Outcome CompulsoryRefund) : Prop :=
  let here := p = x.account ∧ x.lawfullyOwedCents < x.collectedCents ∧
    x.method ∈ [CollectionEvent.levy,.lien,.otherEnforcement]
  let dates := x.overpaymentDay.valid ∧ ∀ d, x.refundClaimFiled = some d → d.valid
  let deadline := Returns.following (Procedure.months x.overpaymentDay (3*12)) x.legalHolidays
  match y with
  | .outside => ¬here
  | .needs s => here ∧
      ((¬dates ∧ s = "Dates of overpayment and claim, if filed") ∨
       (dates ∧ deadline = none ∧ s = "Verified business day at the three-year deadline"))
  | .special _ => False
  | .ordinary r =>
    let timely := ∃ f, x.refundClaimFiled = some f ∧
      x.overpaymentDay.stamp ≤ f.stamp ∧ f.stamp ≤ r.lastFilingDate.stamp
    here ∧ dates ∧ deadline = some r.lastFilingDate ∧
      ((timely ∧ r.mustApproveCentsDespiteOrdinaryLimit + x.lawfullyOwedCents = x.collectedCents) ∨
       (¬timely ∧ r.mustApproveCentsDespiteOrdinaryLimit = 0))

theorem compelled_agrees (p : Account) (x : CompulsoryPayment) :
    compelled p x = true ↔ p = x.account ∧ x.lawfullyOwedCents < x.collectedCents ∧
    x.method ∈ [CollectionEvent.levy,.lien,.otherEnforcement] := by
  unfold compelled
  cases x.method <;> simp <;> grind

theorem compulsory_agrees (p : Account) (x : CompulsoryPayment) (y : Outcome CompulsoryRefund) :
    compulsoryRun p x = y ↔ compulsoryLaw p x y := by
  have h := compelled_agrees p x
  unfold compulsoryRun compulsoryLaw
  simp only [← compelled_agrees,show 3*12=36 by decide]
  rcases y with _ | s | ⟨d,n⟩ | a <;>
    cases x.refundClaimFiled <;> simp <;> grind

def levyExample (p : Account) : CompulsoryPayment :=
  ⟨p,.levy,13000,10000,⟨2022,3,8⟩,some ⟨2025,3,10⟩,[]⟩

def levyRefund (p : Account) : Rule :=
  rule (compulsoryLaw p) (compulsoryRun p) (compulsory_agrees p) (levyExample p)

theorem deadline_over_weekend :
    compulsoryRun .sales (levyExample .sales) = .ordinary ⟨⟨2025,3,10⟩,3000⟩ ∧
    compulsoryRun .sales {levyExample .sales with refundClaimFiled := some ⟨2025,3,11⟩} =
      .ordinary ⟨⟨2025,3,10⟩,0⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
