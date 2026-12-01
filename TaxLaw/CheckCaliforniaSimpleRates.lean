import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

/-- Treasury reports the investment rate to three decimal places in percent. -/
def wholePercent (millipercent : Nat) := (millipercent + 500)/1000

def nearestPercent (yield n : Nat) : Prop :=
  1000*n ≤ yield + 500 ∧ yield < 1000*n + 500

theorem rounding_agrees (millipercent n : Nat) :
    wholePercent millipercent = n ↔ nearestPercent millipercent n := by
  unfold wholePercent nearestPercent; omega

def federalBase2025 (m : Nat) := if m ≤ 6 then 8 else 7

def auctionYield2025 (m : Nat) := if m ≤ 6 then 5383 else 4309

def modifiedPercent (m : Nat) (refund : Bool) :=
  if refund then wholePercent (auctionYield2025 m) else federalBase2025 m + 3

def modifiedRate (m : Nat) (refund : Bool) (n : Nat) : Prop :=
  (refund ∧ ((m < 7 ∧ nearestPercent 5383 n) ∨ (7 ≤ m ∧ nearestPercent 4309 n))) ∨
  (¬refund ∧ ((7 ≤ m ∧ n = 7+3) ∨ (m < 7 ∧ n = 8+3)))

theorem modified_agrees (m n : Nat) (refund : Bool) :
    modifiedPercent m refund = n ↔ modifiedRate m refund n := by
  cases refund <;>
    simp [modifiedPercent,auctionYield2025,federalBase2025,modifiedRate,nearestPercent,wholePercent] <;> grind

structure ModifiedRateQuery where
  day : Date
  paidByStateOnOverpayment : Bool
  principalCents : Nat
  deriving Repr, ToJson, FromJson

structure ModifiedRates where
  annualPercent : Nat
  /-- ratio, not an additional percentage -/
  monthOrFractionRate : Nat × Nat
  simpleInterestPerMonthOrFractionInCents : Nat × Nat
  deriving Repr, DecidableEq, ToJson

def simpleRateRun (x : ModifiedRateQuery) : Outcome ModifiedRates :=
  let pct := modifiedPercent x.day.month x.paidByStateOnOverpayment
  recordWhen (x.day.year == 2025) x.day.valid "Interest accrual date"
    ⟨pct,(pct,1200),(x.principalCents*pct,1200)⟩

def simpleRateLaw (x : ModifiedRateQuery) : Outcome ModifiedRates → Prop :=
  recordLaw (x.day.year = 2025) x.day.valid "Interest accrual date" fun r =>
    modifiedRate x.day.month x.paidByStateOnOverpayment r.annualPercent ∧
    r.monthOrFractionRate = (r.annualPercent,12*100) ∧
    r.simpleInterestPerMonthOrFractionInCents =
      (r.monthOrFractionRate.1*x.principalCents,r.monthOrFractionRate.2)

theorem simpleRate_agrees (x : ModifiedRateQuery) (y : Outcome ModifiedRates) :
    simpleRateRun x = y ↔ simpleRateLaw x y := by
  apply record_agrees
  · simp
  · rfl
  · rintro ⟨a,m,n⟩
    simp [← modified_agrees]; grind

def simpleRates : Rule :=
  rule simpleRateLaw simpleRateRun simpleRate_agrees ⟨⟨2025,6,30⟩,false,120000⟩

theorem auction_halfway_and_july_switch :
    wholePercent 4499 = 4 ∧ wholePercent 4500 = 5 ∧ modifiedPercent 6 true = 5 ∧
    modifiedPercent 7 true = 4 ∧ modifiedPercent 6 false = 11 ∧ modifiedPercent 7 false = 10 := by
  decide +kernel

end TaxLaw.CheckCalifornia
