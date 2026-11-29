import TaxLaw.StatutoryAuthority
import TaxLaw.ProceedsAndCounty
namespace TaxLaw.ConstructionLaw
open Lean
open Examination (Nonbinding)
/- §7806(a) concerns the reference itself. Clause (b) also reaches
   the sidenotes and ancillary tables of pre-enactment prints. -/
inductive Material where
 | seeWithinTitle | seeOtherLaw | location | grouping
 | tableOfContents | tableOfCrossReferences | outline | analysis | description
 | priorPrintSidenote | priorPrintAncillaryTable
 | otherReference | lawBeingReferenced
 deriving Repr,DecidableEq,FromJson,ToJson
def kind : Material → Option Nonbinding
 | .seeWithinTitle | .seeOtherLaw => some .seeCrossReference
 | .location | .grouping => some .titlePlacement
 | .otherReference | .lawBeingReferenced => none
 | _ => some .contentsOrOutline
def independent (x : Material) : Option Bool :=
  (kind x).map Examination.interpretiveEffect
theorem scope_of_7806 (x : Material) (v : Bool) :
    independent x = some v ↔
      x ≠ .otherReference ∧ x ≠ .lawBeingReferenced ∧ v = false := by
  cases x <;> simp [independent,kind,Examination.interpretiveEffect]

/-- Keep substantive rules, in order. Never drop a tax at the other end
    of the reference, a limitation incorporated by reference or a duty. -/
inductive Enactment (Rule : Type) where
 | pointer : Nonbinding → Enactment Rule
 | operative : Rule → Enactment Rule

def operative {R : Type} : Enactment R → Option R
 | .pointer _ => none
 | .operative r => some r
def step {R S : Type} (apply : S → R → S) (s : S) : Enactment R → S
 | .pointer _ => s
 | .operative r => apply s r
theorem substantive_rules_retained {R S : Type} (rules : List (Enactment R))
    (apply : S → R → S) (s : S) :
    rules.foldl (step apply) s = (rules.filterMap operative).foldl apply s := by
  induction rules generalizing s with
  | nil => rfl
  | cons p more ih => cases p <;> simp only [List.filterMap_cons,List.foldl_cons,operative,step,ih]
theorem placement_immaterial {R S : Type} (a b : List (Enactment R))
    (h : a.filterMap operative = b.filterMap operative)
    (apply : S → R → S) (s : S) :
    a.foldl (step apply) s = b.foldl (step apply) s := by
  rw [substantive_rules_retained, substantive_rules_retained, h]
end TaxLaw.ConstructionLaw
