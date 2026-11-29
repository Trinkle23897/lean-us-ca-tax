import TaxLaw.SpecialTrusts

namespace TaxLaw.TrustIncome
open Lean SourceReading

inductive TrustType where
  | annuity | unitrust | netIncome (makeUp : Bool)
  deriving Repr, FromJson, ToJson, DecidableEq

structure Remainder where
  kind : TrustType
  fundingMarket : Nat
  lastAnnualNetValue : Nat
  fixedRateBP : Nat
  termYearsElseLife : Option Nat
  remainder7520 : Nat
  fiduciaryIncome : Nat
  missedPreviously : Nat
  ordinaryBalance : Nat
  capitalBalance : Nat
  otherBalance : Nat
  usUBTI : Nat
  californiaUBTI : Nat
  wages : Nat
  /-- One initial contribution. Proper remainder, at least annual
      payments, measuring lives, perpetuity, sufficient principal
      and all other tests verified. Income is investment interest,
      long-term gains, non-PAB exempt interest and corpus. -/
  instrumentAndPreferenceClassesReviewed : Bool
  deriving Repr, FromJson, ToJson

def qualifies (x : Remainder) :=
  x.instrumentAndPreferenceClassesReviewed && x.fundingMarket > 0 &&
    x.fixedRateBP ≥ 500 && x.fixedRateBP ≤ 5000 && 10*x.remainder7520 ≥ x.fundingMarket &&
    !x.termYearsElseLife.any (fun n => n == 0 || n > 20)

def payoutRate (x : Remainder) :=
  DRD.ratio x.fixedRateBP 10000 (if x.kind == .annuity then x.fundingMarket else x.lastAnnualNetValue)
def payment (x : Remainder) :=
  let base := payoutRate x
  match x.kind with
  | .netIncome true => min x.fiduciaryIncome (base+x.missedPreviously)
  | .netIncome false => min x.fiduciaryIncome base
  | _ => base

def makeupAfter (x : Remainder) :=
  if x.kind == .netIncome true then payoutRate x+x.missedPreviously-payment x else 0
def carried (x : Remainder) :=
  classify (payment x) x.ordinaryBalance x.capitalBalance x.otherBalance

def trustUBTI (x : Nat) := (California.schedule (California.bands .single) x).toNat
def stateUnrelated : Article "CA:17651" :=
  ⟨direct (fun z : Bool × Nat => z.1) (fun z => trustUBTI z.2)⟩
def crtTax : Article "CA:17755" :=
  ⟨direct (fun x : Nat × Remainder => x.1 ≥ 2014 && qualifies x.2)
    (fun x => trustUBTI x.2.californiaUBTI)⟩
def tiers : Article "US:664" :=
  ⟨direct qualifies (fun x => (payment x,makeupAfter x,carried x,x.usUBTI))⟩

theorem net_payments (x : Remainder) (u : x.kind = .netIncome true) :
    makeupAfter x+payment x = payoutRate x+x.missedPreviously ∧ payment x ≤ x.fiduciaryIncome := by
  simp [makeupAfter,payment,u]; omega

structure RemainderResult where
  fixedPayment : Nat
  actualPayment : Nat
  missedForMakeUp : Nat
  byTier : Four
  federalExcise : Nat
  californiaRegularUBTI : Nat
  owner : Personal.Output
  deriving Repr, ToJson

def distribute (x : Remainder) : Except String RemainderResult := do
  if !qualifies x || x.remainder7520 > x.fundingMarket ||
      (x.kind != .netIncome true && x.missedPreviously > 0) ||
      x.wages < 60000 || x.wages+payment x > 200000 then
    throw "Review actuarial and charitable qualification, prior balances, tax categories, §1411 and special payments"
  let v := carried x
  let hh := {California.Examples.worker with
    wages := x.wages, longTermGains := v.next,taxableInterest := v.top,taxExemptInterest := v.third}
  let result ← Personal.calculate (ResidencyFlow.blank hh .resident)
  return ⟨payoutRate x,payment x,makeupAfter x,v,x.usUBTI,trustUBTI x.californiaUBTI,result⟩

def trustCase (kind : TrustType) (ubi := 0) : Remainder :=
  ⟨kind,1000000,1200000,500,some 10,470000,65000,if kind == .netIncome true then 8000 else 0,
    25000,28000,6000,ubi,ubi,120000,true⟩

theorem classification :
    carried (trustCase .annuity) = ⟨25000,25000,0,0⟩ ∧
    carried (trustCase (.netIncome true)) = ⟨25000,28000,6000,6000⟩ := by decide +kernel

end TaxLaw.TrustIncome
