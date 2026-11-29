import TaxLaw.PermanentCharitableFunds
namespace TaxLaw.FiduciaryLaw
open Lean
/-- Reg. §1.681(a)-2. The normal ratio uses income without
    §§642(b), 642(c) and 661(a). The denominator is nonnegative.
    Separate substantiation may establish a different allocation.
    The §512(b)(11) amount is determined from actual payments,
    including the applicable §170 limits, before this computation. -/
structure TaxableCharity where
  eligiblePaid : Nat
  eligibleReserved : Nat
  incomeBeforeThreeDeductions : Nat
  unrelated512WithoutCharity : Nat
  substantiatedAllocation : Option Nat
  allowed512b11FromPayments : Nat
  deriving Repr, ToJson, FromJson

def potential642 (x : TaxableCharity) := x.eligiblePaid+x.eligibleReserved

def unrelatedPortion (x : TaxableCharity) : Option Nat :=
  match x.substantiatedAllocation with
  | some n => if n ≤ potential642 x then some n else none
  | none =>
    if x.unrelated512WithoutCharity=0 then some 0
    else if x.incomeBeforeThreeDeductions=0 then none
    else some (DRD.ratio (min x.incomeBeforeThreeDeductions x.unrelated512WithoutCharity)
                         x.incomeBeforeThreeDeductions (potential642 x))

theorem allocation_cannot_exceed_gift (x : TaxableCharity) (d : Nat)
    (e : unrelatedPortion x=some d) : d≤potential642 x := by
  have cap := share_bound
    ⟨min x.incomeBeforeThreeDeductions x.unrelated512WithoutCharity,x.incomeBeforeThreeDeductions⟩
      (Nat.min_le_left ..) (potential642 x)
  unfold share at cap
  cases h : x.substantiatedAllocation <;> simp [unrelatedPortion,h] at e <;> grind

structure LimitedGift where
  allocated : Nat
  withheld : Nat
  permitted : Nat
  deriving Repr, ToJson, DecidableEq

def giftLimit (x : TaxableCharity) : Option LimitedGift :=
  if x.allowed512b11FromPayments>x.eligiblePaid then none
  else (unrelatedPortion x).map fun v =>
    let denied := v-x.allowed512b11FromPayments
    ⟨v,denied,potential642 x-denied⟩

theorem no_excess_over_actual_payment (x : TaxableCharity) (v : LimitedGift) :
    giftLimit x=some v ↔ x.allowed512b11FromPayments≤x.eligiblePaid ∧
      unrelatedPortion x=some v.allocated ∧
      v.withheld + min v.allocated x.allowed512b11FromPayments=v.allocated ∧
      v.withheld+v.permitted=potential642 x := by
  cases v
  cases h : unrelatedPortion x with
  | none => simp [giftLimit,h]
  | some d =>
    have k := allocation_cannot_exceed_gift x d h
    simp [giftLimit,h];omega

/-- Uses the amounts specified in the regulation's examples.
    Its historical percentage is not assumed for other taxpayers. -/
def charityExample (paid : Nat) : TaxableCharity := ⟨paid,0,50000,30000,none,6000⟩
theorem regulatory_charity :
  giftLimit (charityExample 25000)=some ⟨15000,9000,16000⟩ ∧
  giftLimit (charityExample 10000)=some ⟨6000,0,10000⟩ ∧
  giftLimit ⟨0,25000,50000,30000,none,0⟩=some ⟨15000,15000,10000⟩ := by decide +kernel
end TaxLaw.FiduciaryLaw
