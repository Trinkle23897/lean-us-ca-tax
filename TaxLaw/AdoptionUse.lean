import TaxLaw.AdoptionFindings
import TaxLaw.ListedChild
namespace TaxLaw.Norms
open Lean
open PersonalCredit
-- The declared alternative must actually be prescribed by the
-- Secretary. Presenting details not known is not required.
def identifiedAdoption (allKnownNameAgeTIN alternativePrescribed alternateSupplied : Bool) :=
  if alternativePrescribed then alternateSupplied else allKnownNameAgeTIN
theorem needed_proof (p : Adoption) (details joint : Bool)
    (ordinary : p.jointOrEligibleSeparateAndIdentification =
       (joint && identifiedAdoption details false false)) :
    Quoted.interpret (.directive needID) (some true) (conveyed (some details) none) =
      yesEntry .deny (!details) ∧
    (!details → qualifiedExpense p = 0) ∧ identifiedAdoption false true true := by
  refine ⟨excepted_effect needID .unlessTail _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  simp [ordinary,identifiedAdoption,qualifiedExpense]; grind
theorem oldest_claim_first (n room : Nat) (following : List Nat) :
    Quoted.interpret (.directive earlierFirst) (some true) (conveyed (some true) none) =
       yesEntry .affirm true ∧
    (unspent room (n::following)).head? = some (n-room) ∧
    (unspent room (n::following)).tail.sum = following.sum-(room-n) := by
  refine ⟨sufficient_effect earlierFirst .purposes _ _ (by check_words) rfl (by decide) rfl rfl rfl,?_⟩
  simp [unspent,(fifo following (room-n)).1]

def reducedBasis (basis credit : Nat) :=
  if credit ≤ basis then some (basis-credit) else none
def statuteYears (current originating : Nat) := originating ≤ current && current ≤ originating+5
theorem credit_lifetime (year created b c n : Nat) :
    (!statuteYears (created+6) created ∧ statuteYears (created+5) created) ∧
    (statuteYears year created → created ≤ year) ∧
    (reducedBasis b c = some n ↔ n+c=b) := by simp [statuteYears,reducedBasis]; omega

-- Increments use the base for 2001 under §§23 and 137;
-- the first indexing year for refundable dollars is 2026
-- and uses 2024 as the reference. No indexing for the $40k span.
def indexedTen (base bp : Nat) := 10*((base*(10000+bp)+50000)/100000)
def refundLimit (year bp : Nat) :=
  if year < 2025 then 0 else if year = 2025 then 5000 else indexedTen 5000 bp
theorem adoption_increment (amount increaseBP : Nat) :
    Lists.read (.quantity .product) [36,37] (Lists.pair 36 37 amount increaseBP) =
      .resolved (.amount ⟨(amount:Int)*increaseBP,1⟩) ∧
    indexedTen amount increaseBP % 10 = 0 ∧ refundLimit 2025 increaseBP = 5000 := by
  simp [Lists.read,Lists.select,Lists.amount,Lists.pair,Lists.Values.positions,Lists.Operator.arityOk,
        indexedTen,refundLimit]
theorem plan_increment (bp : Nat) :
    Lists.read (.quantity .product) [16,17] (Lists.pair 16 17 150000 bp) =
      .resolved (.amount ⟨150000*(bp:Int),1⟩) ∧
    (∀ e, adoptionAllowed e 259190 = e ∧ adoptionAllowed e (259190+40000) = 0) := by
  simp [Lists.read,Lists.select,Lists.amount,Lists.pair,Lists.Values.positions,Lists.Operator.arityOk,
     adoptionAllowed]; omega
end TaxLaw.Norms
