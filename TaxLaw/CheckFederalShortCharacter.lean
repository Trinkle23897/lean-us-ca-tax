import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalShortPeriods

namespace TaxLaw.CheckFederalShortCharacter
open Lean StatutoryCheck

open CheckFederalShortPeriods

-- Quantities have one common unit. Use net transaction proceeds
-- and basis of the delivered block. No rounding before summation.
structure Closing where
  gainCents : Int
  capital : Bool
  longWithoutReset : Bool
  deliveredLot : Option Nat
  resetUnitsAmongOverridden : Option Nat
  deriving Repr, DecidableEq

structure Characters where
  centsDenominator : Nat
  ordinaryNumerator : Int
  shortTermNumerator : Int
  longTermNumerator : Int
  overriddenUnits : Nat
  deriving Repr, DecidableEq, ToJson

def overrideCount (c : Closing) (h : Inventory) :=
  if c.gainCents = 0 then 0 else if c.gainCents > 0 then h.forcedShortOnGain else h.forcedLongOnLoss

def resetCount (c : Closing) (h : Inventory) :=
  let r := h.resets.filter (fun item => some item.lot == c.deliveredLot)
  if !c.longWithoutReset then 0 else (r.map Reset.units).sum

-- Sometimes a block is both partly reset under (b)(2) and
-- partly governed by a character override under (e)(1). Require
-- actual lot tracing only when it can change the answer.
def overlap (size k r : Nat) (u : Option Nat) : Option Nat :=
  let low := k+r-size
  let high := min k r
  if low = high then some high else
    u.filter (fun x => low ≤ x && x ≤ high)

def possibleOverlap (size k r t : Nat) : Prop :=
  t ≤ k ∧ t ≤ r ∧ k+r ≤ size+t

theorem traced (n k r t : Nat) (hk : k ≤ n) (hr : r ≤ n) (record : Option Nat) :
    overlap n k r record = some t ↔ possibleOverlap n k r t ∧
      (record = some t ∨ ∀ j, possibleOverlap n k r j → j = t) := by
  have unique : (∀ j, possibleOverlap n k r j → j = t) ↔ k+r-n = min k r ∧ t = min k r := by
    apply Iff.intro
    · intro h
      have x := h (k+r-n) (by unfold possibleOverlap; omega)
      have y := h (min k r) (by unfold possibleOverlap; omega)
      omega
    · unfold possibleOverlap; omega
  rw [unique]
  simp only [overlap,possibleOverlap]
  cases record <;> simp [Option.filter] <;> grind

def classify (n : Nat) (c : Closing) (i : Inventory) : Option Characters :=
  let gain := c.gainCents
  if !c.capital then some ⟨n,gain*n,0,0,0⟩ else do
    let k := min n (overrideCount c i)
    let r := min n (resetCount c i)
    let shared ← overlap n k r c.resetUnitsAmongOverridden
    let normalLong := if c.longWithoutReset then n-k-(r-shared) else 0
    let l := normalLong + if gain < 0 then k else 0
    return ⟨n,0,gain*(n-l),gain*l,k⟩

def unitsDue (c : Closing) (q k r t : Nat) :=
  let short := (if c.gainCents < 0 then 0 else k) +
    (if c.longWithoutReset then r-t else q-k)
  Characters.mk q 0 (c.gainCents*short) (c.gainCents*((q : Int)-short)) k

def classification (n : Nat) (c : Closing) (i : Inventory) :=
  let k := min n (overrideCount c i)
  let r := min n (resetCount c i)
  if c.capital then
    (overlap n k r c.resetUnitsAmongOverridden).map (unitsDue c n k r)
  else some (Characters.mk n (n*c.gainCents) 0 0 0)

theorem both_sides (c : Closing) (n k r j : Nat) (hk : k ≤ n)
    (h : possibleOverlap n k r j) :
    let l := (if c.longWithoutReset then n-k-(r-j) else 0)+(if c.gainCents < 0 then k else 0)
    Characters.mk n 0 (c.gainCents*(n-l)) (c.gainCents*l) k = unitsDue c n k r j := by
  unfold possibleOverlap at h
  dsimp only [unitsDue]
  split <;> split <;> congr 2 <;> omega

theorem sale_character (n : Nat) (c : Closing) (i : Inventory) :
    classify n c i = classification n c i := by
  let k := min n (overrideCount c i)
  let r := min n (resetCount c i)
  have hk : k ≤ n := Nat.min_le_left _ _
  have hr : r ≤ n := Nat.min_le_left _ _
  simp only [classify,classification,show min n (overrideCount c i)=k from rfl,
    show min n (resetCount c i)=r from rfl]
  cases c.capital <;> simp [Int.mul_comm (n:Int)]
  cases h : overlap n k r c.resetUnitsAmongOverridden <;> simp
  exact both_sides _ _ _ _ _ hk ((traced _ _ _ _ hk hr _).mp h).1

theorem net_conserved (n : Nat) (c : Closing) (i : Inventory) (t : Characters)
    (h : classify n c i = some t) :
    t.ordinaryNumerator + t.shortTermNumerator + t.longTermNumerator =
      c.gainCents*t.centsDenominator := by
  rw [sale_character,classification] at h
  split at h <;> simp only [Option.some.injEq,Option.map_eq_some_iff] at h
  · obtain ⟨_,_,rfl⟩ := h
    simp [unitsDue,Int.mul_sub]
    omega
  · subst t
    simp [Int.mul_comm]

end TaxLaw.CheckFederalShortCharacter
