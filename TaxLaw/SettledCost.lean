import TaxLaw.CorrectionOnSale
import TaxLaw.DispositionBasis
namespace TaxLaw.RealLaw
open Lean
-- The settlement statement removes amounts paid on the purchaser's
-- own account from the cost of acquiring the property. The seller
-- omits the reimbursements too. No assumption that gross proceeds
-- or a prior county assessment alone determines taxable gain.
structure Payment where
  cashToSellerIncludingReimbursement : Nat
  otherPropertyFMV : Nat
  reimbursedForPurchasersTax : Nat
  purchaserPaidOwnTaxDirect : Nat
  purchaserAssumedSellersTax : Nat
  deriving Repr,ToJson,FromJson
def settlement (buyer : Bool) (x : Payment) : Option Nat :=
  if x.reimbursedForPurchasersTax > x.cashToSellerIncludingReimbursement then none else
  let p := x.cashToSellerIncludingReimbursement+x.otherPropertyFMV
  some (if buyer then Disposition.price
             ⟨p+x.purchaserPaidOwnTaxDirect+x.purchaserAssumedSellersTax,
               x.reimbursedForPurchasersTax+x.purchaserPaidOwnTaxDirect,none⟩
        else Disposition.realized ⟨x.cashToSellerIncludingReimbursement,x.otherPropertyFMV,
               x.reimbursedForPurchasersTax,x.purchaserAssumedSellersTax,⟨0,0⟩,false,⟨0,0⟩,true,false⟩)
theorem agreed_consideration (buyer : Bool) (x : Payment) (v : Nat) :
    settlement buyer x = some v ↔
      x.reimbursedForPurchasersTax ≤ x.cashToSellerIncludingReimbursement ∧
      v+x.reimbursedForPurchasersTax = x.cashToSellerIncludingReimbursement+x.otherPropertyFMV+x.purchaserAssumedSellersTax := by
    unfold settlement
    split <;> cases buyer <;> simp [Disposition.price,Disposition.realized] <;> omega
def reimbursed (x : Mover) (n : Nat) : Payment :=
   ⟨x.sale.grossProceeds+n,0,n,0,0⟩
theorem both_at_closing (x : Mover) (n : Nat) (v : ClosingReport) (ok : sellAndMove x = .ok v)
    (paid : n*v.cashAllocation.denominator = v.cashAllocation.deniedHere) :
    (v.cashAllocation.myNumerator + n*v.cashAllocation.denominator = v.cashAllocation.denominator*x.sharedYear.annual) ∧
    ∀ buyer, settlement buyer (reimbursed x n) = some x.sale.grossProceeds := by
   have a := (closing_counts_once _ _ (deduction_and_move _ _ ok).2.1).2.1
   refine ⟨by omega,fun buyer => (agreed_consideration _ _ _).mpr ?_⟩
   simp [reimbursed]
-- Bargain-sale basis is apportioned only in computing gain. Express
-- that allocation as a numerator and denominator, including for a
-- sale where the full adjusted basis is independently established.
structure Allocation where
  adjustedForGain : Nat
  adjustedForLoss : Nat
  allowedCharityDeduction : Bool
  amountRealized : Nat
  fairMarket : Nat
  deriving Repr,ToJson,FromJson
def apportion (x : Allocation) : Option (Nat × Nat × Nat) :=
  if x.allowedCharityDeduction then
    if x.fairMarket == 0 || x.amountRealized > x.fairMarket then none
    else some (x.adjustedForGain*x.amountRealized,x.fairMarket,x.adjustedForLoss)
  else some (x.adjustedForGain,1,x.adjustedForLoss)
theorem charity_exception (x : Allocation) (v : Nat × Nat × Nat) :
    apportion x = some v ↔ v.2.2 = x.adjustedForLoss ∧
      (if x.allowedCharityDeduction then
        0 < x.fairMarket ∧ x.amountRealized ≤ x.fairMarket ∧ v.2.1 = x.fairMarket ∧
        v.1 = x.adjustedForGain*x.amountRealized
       else v.1 = x.adjustedForGain ∧ v.2.1 = 1) := by
   obtain ⟨_,_,_⟩ := v
   unfold apportion
   cases x.allowedCharityDeduction <;> simp <;> grind
-- Ordinary personal capital asset. Any dually computed unrecognized
-- gain is removed first; this classification is of recognized gain only.
structure Gain where
  amount : Nat
  includeInGrossIncome : Bool
  long : Bool
  deriving Repr,ToJson,FromJson
def gainEntries (g : Gain) :=
  Personal.addStock {} g.long (if g.includeInGrossIncome then g.amount else 0)
theorem income_period (g : Gain) (p : Capital.Gains) :
    some (gainEntries g) = some p ↔
    (¬g.includeInGrossIncome ∧ p.short = 0 ∧ p.long = 0) ∨
    (g.includeInGrossIncome ∧ g.long ∧ p.short = 0 ∧ p.long = g.amount) ∨
    (g.includeInGrossIncome ∧ ¬g.long ∧ p.short = g.amount ∧ p.long = 0) := by
   cases p;unfold gainEntries Personal.addStock
   cases g.long <;> cases g.includeInGrossIncome <;> simp [eq_comm]
def gainBook (x : Passage) (v : Sold) : Capital.Gains :=
   let h := (afterSale x v.recognizedGain v.longTerm).base.household
   ⟨h.shortTermGains,h.longTermGains⟩
theorem on_the_return (x : Passage) (v : Sold) :
    gainEntries ⟨v.recognizedGain,true,v.longTerm⟩ = gainBook x v := by
  unfold gainBook afterSale gainEntries Personal.addStock
  cases v.longTerm <;> simp
end TaxLaw.RealLaw
