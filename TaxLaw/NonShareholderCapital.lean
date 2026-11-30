import TaxLaw.AcquiringCompanyBasis

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Reg. §1.362-2. First use the purchases motivating the contribution,
-- then exhaust each class in order. The general within-class rule
-- allocates by relative basis. An approved variation needs its own
-- allocation, supplied for all units of the affected class. Enter a
-- single motivating purchase or a verified proportional purchase pool.
inductive BasisCategory where
  | depreciationOnly | amortization | depletion611Not613 | remainder
  deriving Repr, FromJson, ToJson, DecidableEq
def priority : BasisCategory → Nat
  | .depreciationOnly => 0
  | .amortization => 1
  | .depletion611Not613 => 2
  | .remainder => 3
structure RemainingProperty where
  category : BasisCategory
  basis : Nat
  specialReductionApproved : Option Nat := none
  deriving Repr, FromJson, ToJson
structure MoneyCapital where
  received : Date
  amount : Nat
  motivatingPurchases : List (Date × Nat)
  remainingAtPeriodEnd : List RemainingProperty
  selected : Nat := 0
  selectedIsPurchase : Bool := false
  qualifiedOutsideCapitalAndHoldingsConfirmed : Bool
  deriving Repr, FromJson, ToJson
def acquiredTimed (x : MoneyCapital) (p : Date × Nat) :=
  x.received.stamp ≤ p.1.stamp && p.1.stamp < (ISO.afterMonths x.received 12).stamp
def purchaseBase (x : MoneyCapital) :=
  ((x.motivatingPurchases.filter (acquiredTimed x)).map Prod.snd).sum
def inClass (x : MoneyCapital) (c : BasisCategory) :=
  x.remainingAtPeriodEnd.filter (fun p => p.category == c)
def classBasis (x : MoneyCapital) (c : BasisCategory) :=
  ((inClass x c).map (·.basis)).sum
def earlierBasis (x : MoneyCapital) (c : BasisCategory) :=
  ((x.remainingAtPeriodEnd.filter (fun p => priority p.category < priority c)).map (·.basis)).sum
def appliedToCategory (x : MoneyCapital) (c : BasisCategory) :=
  min (classBasis x c) (x.amount-purchaseBase x-earlierBasis x c)
def validCategory (x : MoneyCapital) (c : BasisCategory) :=
  let ps := inClass x c
  ps.all (fun p => p.specialReductionApproved.isNone) ||
    (ps.all (fun p => p.specialReductionApproved.any (· ≤ p.basis)) &&
      (ps.map (fun p => p.specialReductionApproved.getD 0)).sum == appliedToCategory x c)
def validCashCapital (x : MoneyCapital) :=
  x.qualifiedOutsideCapitalAndHoldingsConfirmed && x.received.valid && (ISO.afterMonths x.received 12).valid &&
    x.motivatingPurchases.all (·.1.valid) &&
    [BasisCategory.depreciationOnly,.amortization,.depletion611Not613,.remainder].all (validCategory x) &&
    if x.selectedIsPurchase then (x.motivatingPurchases[x.selected]?).any (acquiredTimed x)
    else x.selected < x.remainingAtPeriodEnd.length
def adjustedCashBasis (x : MoneyCapital) : Nat × Nat :=
  if x.selectedIsPurchase then
    let value := ((x.motivatingPurchases[x.selected]?).map Prod.snd).getD 0
    (value*(purchaseBase x - x.amount),max 1 (purchaseBase x))
  else
    let p := (x.remainingAtPeriodEnd[x.selected]?).getD ⟨.remainder,0,none⟩
    match p.specialReductionApproved with
    | some n => (p.basis-n,1)
    | none =>
      let basis := classBasis x p.category
      (p.basis*(basis-appliedToCategory x p.category),max 1 basis)
theorem category_exhaustion (x : MoneyCapital) (c : BasisCategory) :
    appliedToCategory x c ≤ classBasis x c ∧
    (0 < appliedToCategory x c → purchaseBase x + earlierBasis x c < x.amount) := by
  unfold appliedToCategory; omega
def capitalPurchases (d : Nat) : MoneyCapital :=
  {received := ⟨2024,6,30⟩,amount := 950,motivatingPurchases := [(⟨2025,6,d⟩,310)],
   remainingAtPeriodEnd := [⟨.depreciationOnly,100,none⟩,⟨.depreciationOnly,300,none⟩,
     ⟨.amortization,500,none⟩,⟨.amortization,700,none⟩],
   selected := 2, qualifiedOutsideCapitalAndHoldingsConfirmed := true}
theorem twelve_month_allocation :
    validCashCapital (capitalPurchases 29) ∧
    purchaseBase (capitalPurchases 29) = 310 ∧
    appliedToCategory (capitalPurchases 29) .amortization = 240 ∧
    adjustedCashBasis (capitalPurchases 29) = (400*1200,1200) ∧
    purchaseBase (capitalPurchases 30) = 0 ∧
    appliedToCategory (capitalPurchases 30) .amortization = 550 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
