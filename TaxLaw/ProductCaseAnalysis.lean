import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
def termsBranches {X : Type} (number : String) (t : X → Terms) :
 LocalCases.Branches X Products.Effect where
   subject := fun x => number == (t x).sectionNumber && (t x).eligible
   overrideRule := fun x => (t x).excepted
   elsewhere := fun x => if number=(t x).sectionNumber then some .noGrant else none
   normal := fun x => some (t x).ordinary
   exceptional := fun x => some (t x).alternative

theorem classified_branch {X : Type} (k : String) (t : X → Terms) (x : X) :
 byNumber k (t x).classify=(termsBranches k t).assigned x := by
 simp [byNumber,Terms.classify,LocalCases.Branches.assigned,termsBranches];grind

theorem use_entitlement {X : Type} (k : String) (t : X → Terms) (f : X → Option Products.Effect)
 (allInputs : ∀ x v, f x=some v ↔ entitlement (t x) k v) (x : X) :
 f x=(termsBranches k t).assigned x := by
 rw [←classified_branch]
 have equalForAll (v) : f x=some v ↔ byNumber k (t x).classify=some v :=
    (allInputs x v).trans (authorized_effect ..).symm
 cases a : f x <;> cases b : byNumber k (t x).classify <;> grind
end TaxLaw.SaleExemptionsLaw
