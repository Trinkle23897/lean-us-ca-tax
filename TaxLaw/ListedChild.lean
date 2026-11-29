import TaxLaw.ListedRule
import TaxLaw.MinorTargets
namespace TaxLaw.Lists
open Lean
open Taxable

def pair (i j : Nat) (x y : Int) : Evidence :=
  ⟨some true,.amounts 1 [(i,x),(j,y)]⟩

theorem add_pair (i j a b : Nat) :
    read (.quantity .sum) [i,j] (pair i j a b) = .resolved (.amount ⟨(a+b:Nat),1⟩) := by
  simp [read,select,pair,Values.positions,amount,Operator.arityOk]

theorem larger_pair (i j a b : Nat) :
    read (.quantity .greater) [i,j] (pair i j a b) = .resolved (.amount ⟨(max a b:Nat),1⟩) := by
  simp [read,select,pair,Values.positions,amount,Operator.arityOk]
  omega

def parentShare (p : FamilyTax) :=
  ((p.parentIncludingEntirePool-p.parentAlone) * netUnearned p.child + pooled p/2)/pooled p

def combined (p : FamilyTax) := p.taxOnChildReducedByNet + parentShare p

/-- Two distinct list operations appear in §1(g)(1). The state uses
    its own regular tax and basis adjustments as inputs to this step. -/
theorem child_tax (p : FamilyTax) (has : netUnearned p.child > 0) :
    read (.quantity .sum) [39,40] (pair 39 40 p.taxOnChildReducedByNet (parentShare p)) =
      .resolved (.amount ⟨combined p,1⟩) ∧
    read (.quantity .greater) [37,38] (pair 37 38 p.childTax (combined p)) =
      .resolved (.amount ⟨allocation p,1⟩) ∧
    tax2025 (.child p) = .taxableMinorAndTINRequired (allocation p) (minor p.child) ∧
    inCalifornia (.family p) = .regularDollars (allocation p) := by
  have whereUsed := ChildRates.return_rows p
  have a : allocation p = max p.childTax (combined p) := by
    simp [allocation,show netUnearned p.child ≠ 0 by omega,combined,parentShare]
  exact ⟨add_pair .., by rw [a]; exact larger_pair .., whereUsed⟩

def minors (q : Minor) : Evidence :=
  ⟨some true,.checks [(42,some (Family.ageSupport q.age q.earned911 q.support q.student)),
   (46,some q.parentAlive), (47,some (!q.filesJoint))]⟩

theorem age_parent_joint (q : Minor) :
    read (.logic .allOf) [42,46,47] (minors q) = .resolved (.test (.condition (minor q))) := by
  unfold minors minor
  cases q.parentAlive <;> cases q.filesJoint <;>
    cases Family.ageSupport q.age q.earned911 q.support q.student <;> decide +kernel
end TaxLaw.Lists
