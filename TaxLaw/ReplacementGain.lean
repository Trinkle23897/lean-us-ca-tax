import TaxLaw.HedgedOwnership
namespace TaxLaw.Norms
open Lean
open Roll
theorem ordinary_bar (x : Assets.GeneralRoll) (h : x.ordinaryIncome) :
    Quoted.interpret (.directive notOrdinary) (some true) (conveyed none none) = yesEntry .deny true ∧
    Assets.deferred x = 0 := by
  refine ⟨legal_finding notOrdinary (by check_words) rfl rfl _ rfl,?_⟩
  simp [Assets.deferred,h]

def costPurchase (unadjustedButForDeferralEquals1012Cost : Bool) (r : Replacement) (d : Date) :=
  if unadjustedButForDeferralEquals1012Cost then Roll.available d r else 0
theorem no_cost_reuse (r : Replacement) (y : Bool) (d : Date)
    (verified : r.previouslyUsedCost ≤ r.cost) :
    costPurchase y r d + r.previouslyUsedCost ≤ r.cost ∧
    (costPurchase y r d > 0 → y ∧ window d r.date ∧ r.qsbsFirstSixAndRedemptions = some true) := by
  simp only [costPurchase,Roll.available]; grind

theorem oldest_reduced (a : Sale) (q : Bool) (h : a.original.gain ≤ a.amountRealized) :
    let r := transfer a q
    let nonzero := decide (0 < r.postponed)
    Quoted.interpret (.directive reduceNextBasis) (some true) (conveyed (some nonzero) none) =
       yesEntry .affirm nonzero ∧
    (r.bases.map (·.deferred)).sum = r.postponed ∧
    (∀ first xs, a.purchases = first::xs →
       (r.bases.head?.map (·.deferred)) = some (min r.postponed (Roll.available a.original.sold first))) := by
  refine ⟨sufficient_effect reduceNextBasis .ifLead _ _ (by check_words) rfl (by decide) rfl rfl rfl,
          (both_books a q h).2,?_⟩
  intro f xs e
  simp only [transfer,e,assign];rfl

theorem independent_state_gain (g c : Nat) (k : QSBS.Tier) (old : Bool) :
    Quoted.interpret (.directive gainRule) (some true) (conveyed none none) = yesEntry .deny true ∧
    (QSBS.split g c k old).stateGain = g :=
  ⟨legal_finding gainRule (by check_words) rfl rfl _ rfl,rfl⟩
theorem independent_replacements (a : Sale) (q : Bool) :
    Quoted.interpret (.directive replacementRule) (some true) (conveyed none none) = yesEntry .deny true ∧
    (transfer a q).californiaGain = a.original.gain ∧
    (∀ b ∈ (transfer a q).bases, b.federalBasis + b.deferred = b.stateBasis) :=
  ⟨legal_finding replacementRule (by check_words) rfl rfl _ rfl,rfl,basis_difference a.original.sold a.purchases (transfer a q).postponed⟩

-- Keep the §1045(b)(4), §1202 and ordinary capital-gain
-- holding periods distinct. A replacement sale can therefore
-- produce the same aggregate gain with a different character.
inductive Clock where
  | applyingRollover | zoneStatus | activeStatus | capitalTerm | exclusionTerm
  deriving DecidableEq
def inheritedTime (deferred : Nat) (purpose : Clock) :=
  Assets.holding (.replacement1045or1397B (deferred > 0)
    (purpose == .applyingRollover || purpose == .zoneStatus || purpose == .activeStatus))
theorem property_clock (n : Nat) (p : Clock) :
    inheritedTime n p = .includePeriod ↔ 0 < n ∧ (p = .capitalTerm ∨ p = .exclusionTerm) := by
  cases p <;> simp [inheritedTime,Assets.holding,Assets.tack] <;> omega
def netAfterSale (g deferred cost closed : Nat) : Int :=
  (g-deferred:Nat) + (closed:Int) - (cost-deferred:Nat)
theorem deferral_unwinds (g proceeds cost value : Nat) (ok : g ≤ proceeds) :
    netAfterSale g (postpone g proceeds cost) cost value = (g:Int) + value - cost := by
  simp only [netAfterSale,postpone];omega
end TaxLaw.Norms
