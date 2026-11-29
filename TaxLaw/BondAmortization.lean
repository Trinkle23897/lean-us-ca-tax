import TaxLaw.SourceReading

namespace TaxLaw.DebtCost
open SourceReading Lean

structure Coupon where
  obligationOtherThanInventoryOrCustomerSales : Bool
  /-- Ordinary fixed coupon bond. Net of conversion feature and
      other adjustments. No call, disposition or principal reduction. -/
  adjustedAcquisitionAtOpenCents : Nat
  principalAtMaturityCents : Nat
  couponCents : Nat
  yieldPerPeriodTimesTenMillion : Nat
  taxable : Bool
  electionCoversThisTaxableBond : Bool
  deriving Repr, ToJson, FromJson

def interestYield (b : Coupon) :=
  (b.adjustedAcquisitionAtOpenCents*b.yieldPerPeriodTimesTenMillion+5000000)/10000000

def remainingPremium (b : Coupon) := b.adjustedAcquisitionAtOpenCents-b.principalAtMaturityCents
def premium (b : Coupon) :=
  if !b.taxable || b.electionCoversThisTaxableBond
  then min (remainingPremium b) (b.couponCents-interestYield b) else 0

structure CouponResult where
  incomeCents : Nat
  taxFreeCents : Nat
  amortizedCents : Nat
  remainingBasisCents : Nat
  deriving Repr, ToJson, DecidableEq

def settle (b : Coupon) : CouponResult :=
  let p := premium b
  let i := b.couponCents-p
  ⟨if b.taxable then i else 0,if b.taxable then 0 else i,p,b.adjustedAcquisitionAtOpenCents-p⟩

theorem two_ledgers (b : Coupon) :
    let p := settle b
    p.incomeCents+p.taxFreeCents+p.amortizedCents = b.couponCents ∧
    p.remainingBasisCents+p.amortizedCents = b.adjustedAcquisitionAtOpenCents := by
  simp only [settle,premium,remainingPremium]
  split <;> split <;> omega

def couponOK (b : Coupon) := b.obligationOtherThanInventoryOrCustomerSales &&
  b.adjustedAcquisitionAtOpenCents > b.principalAtMaturityCents && b.principalAtMaturityCents > 0 &&
  interestYield b ≤ b.couponCents

def market : Article "US:171" := ⟨direct couponOK settle⟩
def amortize : Article "CA:24360" := ⟨market.rule⟩
def amount : Article "CA:24361" :=
  ⟨direct couponOK (fun b => (remainingPremium b,premium b))⟩

structure Election where
  electedYear : Nat
  thisYear : Nat
  taxableHeldAtStartOrSubsequentlyAcquired : Bool
  revocationWithConsentYear : Option Nat

def allLater (e : Election) :=
  e.taxableHeldAtStartOrSubsequentlyAcquired && e.thisYear ≥ e.electedYear &&
    !e.revocationWithConsentYear.any (· ≤ e.thisYear)

def allBonds : Article "CA:24362" := ⟨direct (fun _ => true) allLater⟩
def debtObligation : Article "CA:24363" :=
  ⟨direct (fun _ : Bool × Bool × Bool => true) (fun (debt,inventory,customers) =>
    debt && !inventory && !customers)⟩
def reduceCoupon : Article "CA:24363.5" :=
  ⟨direct (fun x => couponOK x && x.taxable) (fun x => ((settle x).incomeCents,0))⟩

structure Comparison where
  bond : Coupon
  stateTaxable : Bool
  stateElection : Bool
  sameOpeningBasisFixedNoncallableAndCouponConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure CouponPair where
  federal : CouponResult
  california : CouponResult
  deriving Repr, ToJson, DecidableEq

def coupons (x : Comparison) : Except String CouponPair :=
  if couponOK x.bond && x.sameOpeningBasisFixedNoncallableAndCouponConfirmed then
    .ok ⟨settle x.bond,settle {x.bond with taxable := x.stateTaxable,electionCoversThisTaxableBond := x.stateElection}⟩
  else .error "Review yield, taxable status, basis and elections for each jurisdiction"

def printed550 (caElection := true) : Comparison :=
  ⟨⟨true,11000000,10000000,1000000,807439,true,true⟩,true,caElection,true⟩

theorem coupon_irs :
    settle (printed550 true).bond = ⟨888183,0,111817,10888183⟩ := by decide +kernel

end TaxLaw.DebtCost
