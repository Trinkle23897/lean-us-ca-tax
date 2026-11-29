import TaxLaw.SpouseMaintenance
namespace TaxLaw.ReceiptsLaw
open Lean
open Alimony
def StartsEarlier (s : Support) (ca : Bool) :=
   (∃ p ∈ s.payments, 0 < tracked s.instrument ca p ∧ p.day.year = 2023) ∧
    (∀ p ∈ s.payments, p.day.year < 2023 → tracked s.instrument ca p = 0)
theorem first_payment_in_2023 (s : Support) (ca : Bool) :
   firstYear s ca = 2023 ↔ StartsEarlier s ca := by
   let next := fun (n : Nat) (p : Payment) =>
     if tracked s.instrument ca p = 0 then n else min n p.day.year
   have k (xs : List Payment) (n : Nat) :
     xs.foldl next n = 2023 ↔ 2023 ≤ n ∧
     (n = 2023 ∨ ∃ p ∈ xs, 0 < tracked s.instrument ca p ∧ p.day.year = 2023) ∧
     (∀ p ∈ xs, p.day.year < 2023 → tracked s.instrument ca p = 0) := by
     induction xs generalizing n with
     | nil => simp;omega
     | cons e xs h =>
       rw [List.foldl_cons,h]
       simp only [List.mem_cons,exists_eq_or_imp,forall_eq_or_imp,next]
       grind
   simpa [firstYear,StartsEarlier,next] using k s.payments 9999
def reviewTotals (s : Support) (ca : Bool) :=
   let one := total s ca true 2023
   let two := total s ca true 2024
   let three := total s ca true 2025
   let excess2 := two-(three+15000)
   let average2 := min two (three+15000) + three
   2*excess2 + (2*one-(average2+30000))
theorem split_excess (one two three : Nat) :
    excess one two three = (2*(two-(three+15000)) +
      (2*one-(min two (three+15000)+three+30000))+1)/2 := by
  unfold excess
  have k : two - (two - (three+15000)) = min two (three+15000) := by omega
  dsimp only; rw [k];omega
theorem assigned_in_third (s : Support) (ca : Bool) :
   recapture s ca = (if firstYear s ca = 2023 ∧ ¬s.ceasedOnDeathOrPayeeRemarriage then
      (reviewTotals s ca+1)/2 else 0) := by
  have k := split_excess (total s ca true 2023) (total s ca true 2024) (total s ca true 2025)
  change excess _ _ _ = (reviewTotals s ca+1)/2 at k
  simp only [recapture,Bool.and_eq_true,Bool.not_eq_true']
  grind
def eligibleHistory (x : Support) :=
    x.verifiedCompleteHistoryTinNoTrustOrOtherInstruments && x.instrument.executed.valid &&
    x.instrument.executed.year ≥ 1987 && x.instrument.executed.year ≤ 2025 &&
    x.instrument.revisions.all (fun m => m.modified.valid && m.modified.stamp ≥ x.instrument.executed.stamp &&
        m.modified.year ≤ 2025) &&
    x.payments.all (fun p => p.day.valid && x.instrument.executed.stamp ≤ p.day.stamp &&
       p.day.year ≤ 2025 && !(p.day.year == 2025 && p.filingJointWithRecipient) &&
       p.fixedShareOfIncomeForThreeYears ≤ spousal p) &&
    !(firstYear x false == 2023 && elected x.instrument false ⟨2025,12,31⟩)
def alimonyEntry (payer ca : Bool) (x : Support) :=
   if payer == x.payer && eligibleHistory x then some (compute x ca) else none
def AllocatedPayment (payer ca : Bool) (x : Support) (e : Effect) : Prop :=
   x.payer = payer ∧ eligibleHistory x ∧ e.current = total x ca false 2025 ∧
   ((StartsEarlier x ca ∧ ¬x.ceasedOnDeathOrPayeeRemarriage ∧ 2*e.recovered ≤ reviewTotals x ca+1 ∧
             reviewTotals x ca ≤ 2*e.recovered) ∨
     ((¬StartsEarlier x ca ∨ x.ceasedOnDeathOrPayeeRemarriage) ∧ e.recovered = 0)) ∧
    e.included = (if payer then e.recovered else e.current) ∧
    e.deducted = (if payer then e.current else e.recovered) ∧ e.change+e.deducted = e.included
theorem effect_in_third (payer ca : Bool) (x : Support) (v : Effect) :
    alimonyEntry payer ca x = some v ↔ AllocatedPayment payer ca x v := by
  have t := first_payment_in_2023 x ca
  cases v
  simp [alimonyEntry,AllocatedPayment,compute,post,assigned_in_third]
  grind
def decreaseInPayments (year : Nat) (deduct : Bool) : Support :=
  let a := (paysUnder year).instrument
  let pay := fun (y amount : Nat) => Payment.mk ⟨y,12,31⟩ amount 0 0 0 true false true false false false
  ⟨a,deduct,[pay 2023 50000,pay 2024 39000,pay 2025 28000],false,true⟩
end TaxLaw.ReceiptsLaw
