import TaxLaw.HeldDeposit
import TaxLaw.Payments
namespace TaxLaw.Additions
open SourceReading Procedure Merchants Lean
open Remedy
/-- Subsequent nonpayment starts another penalty month on the day after
    each monthly anniversary. Only use for regular April 15 due dates. -/
def partMonths (a b : Date) : Nat :=
  if a.stamp ≥ b.stamp then 0 else
    (12*b.year+b.month)-(12*a.year+a.month)+(if b.day>a.day then 1 else 0)
structure Payment where
  filed : Date
  remainingPaidInOnePayment : Date
  fraudulentFailure : Bool
  filingReasonableWithoutNeglect : Bool
  paymentReasonableWithoutNeglect : Bool
  deriving Repr,ToJson,FromJson
structure LateRow where
  originalUnpaidDollars : Nat
  filingPenaltyMonths : Nat
  paymentPenaltyMonths : Nat
  filingMinimumCents : Nat
  filingCents : Nat
  incrementalPaymentCents : Nat
  totalCents : Nat
  deriving Repr,DecidableEq,ToJson
def ratio (dollars basisPoints : Nat) := (dollars*basisPoints+50)/100
def floorCents (us : Bool) (base : Nat) (afterSixty : Bool) :=
  if afterSixty then 100*min base (if us then 525 else 135) else 0
def caAdditional (gross filing demand : Nat) := gross - (filing + demand)
theorem total_state (gross filing demand : Nat) :
    filing+demand+caAdditional gross filing demand = max gross (filing+demand) := by
  unfold caAdditional; omega
def ordinaryLate (us extended : Bool) (base : Nat) (f : Payment) : LateRow :=
  let shift := if extended then 6 else 0
  let last := months date25 shift
  let file := if f.filingReasonableWithoutNeglect || f.filed.stamp ≤ last.stamp then 0
    else min 5 (partMonths (if us then last else date25) f.filed)
  let overdue := partMonths date25 f.remainingPaidInOnePayment
  let pay := if f.paymentReasonableWithoutNeglect then 0 else min overdue (if us then 50 else 40)
  let raw := file * (if f.fraudulentFailure then 1500 else 500)
  let coord := if us then 50 * min file (pay-shift) else 0
  let lower := floorCents us base (file > 0 && civilDay f.filed > civilDay last+60)
  let fp := max lower (ratio base (raw-coord))
  let pp := ratio base ((if !us && pay>0 then 500 else 0)+50*pay)
  let due := if us then pp else caAdditional pp fp 0
  ⟨base,file,pay,lower,fp,due,fp+due⟩
def failure : Article "US:6651" :=
  ⟨onFacts (fun x : Bool × Nat × Payment => ordinaryLate true x.1 x.2.1 x.2.2)⟩
theorem after_overlap (us e : Bool) (n : Nat) (f : Payment) :
    (ordinaryLate us e n f).filingMinimumCents ≤ (ordinaryLate us e n f).filingCents := by
  apply Nat.le_max_left
theorem cause_relief (us e : Bool) (n : Nat) (f : Payment)
    (a : f.filingReasonableWithoutNeglect) (b : f.paymentReasonableWithoutNeglect) :
    (ordinaryLate us e n f).totalCents = 0 := by
  cases us <;> simp [ordinaryLate,a,b,ratio,caAdditional,floorCents]
def presumedRelief (lateBoth ftbBasedOnFinalFederal finding rebutted : Bool) :=
  lateBoth && ftbBasedOnFinalFederal && finding && !rebutted
def once (year : Nat) (requestIndividual everRequired previouslyGranted filedAll
    paidOthers currentOnAgreement : Bool) :=
  year ≥ 2022 && requestIndividual && (!everRequired || !previouslyGranted) && filedAll &&
    (paidOthers || currentOnAgreement)
theorem cannot_twice (year : Nat) (req all paid plan : Bool) :
    once year req true true all paid plan = false := by simp [once]
end TaxLaw.Additions
