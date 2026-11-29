import TaxLaw.PrintedEffect
namespace TaxLaw.Portion
open Lean
open Quoted
def observed (n d base : Nat) (v : Option Nat := none) : Facts :=
  .percentage ⟨some ⟨n,d⟩,some base,v⟩

def component (n d base : Nat) (v : Option Bool := none) : Result :=
  .resolved (.portion ⟨⟨n*base,d⟩,v⟩)

def rounded (n d base : Nat) := (n*base+d/2)/d

theorem scalar {p : Numeral} {a b n d base : Nat}
    (ok : bounded p) (printed : ratio p = ⟨n,d⟩)
    (verified : 0 < b) (same : n*b = a*d) :
    interpret (.percentage ⟨p,""⟩) (some true) (observed a b base) = component n d base := by
  have pos : 0 < d := by simpa [printed] using rate_denominator p ok
  simp [interpret,Piece.valid,Percent.valid,observed,component,decideLocal,testPortion,
    sameRate,ok,printed,show b ≠ 0 by omega,show d ≠ 0 by omega,same]

theorem tester (p : Numeral) (word : String) (base value n d : Nat)
    (ok : bounded p) (printed : ratio p = ⟨n,d⟩)
    (op : California.Statute.Comparison) (rel : California.Statute.comparison? word = some op)
    (isTest : word ≠ "") :
    interpret (.percentage ⟨p,word⟩) (some true) (observed n d base (some value)) =
      component n d base (some (op.test (value*d) (n*base))) := by
  have pos : 0 < d := by simpa [printed] using rate_denominator p ok
  simp [interpret,Piece.valid,Percent.valid,observed,component,decideLocal,testPortion,
    sameRate,ok,printed,isTest,show d ≠ 0 by omega,rel]

theorem cannot_guess (r : Percent) (x : Basis) (g : Option Bool)
    (missing : x.operative = none ∨ x.base = none ∨ g = none) :
    ∀ v, interpret (.percentage r) g (.percentage x) ≠ .resolved v := by
  intro v h
  unfold interpret at h; split at h <;> try contradiction
  cases g with
  | none => contradiction
  | some b =>
    cases b <;> simp only [decideLocal] at h <;> try contradiction
    rcases missing with k | k | k
    · simp [testPortion,k] at h
    · cases hk : x.operative <;> simp [testPortion,hk,k] at h
    · contradiction
end TaxLaw.Portion
