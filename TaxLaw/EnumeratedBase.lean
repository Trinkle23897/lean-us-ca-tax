import TaxLaw.ApplyConclusion
import TaxLaw.ListedProof
import TaxLaw.GrossIncome
namespace TaxLaw.OrdinaryBase
open Lean
open Lists
def matchedFacts (ps : List Nat) (p : Nat → Bool) : Evidence :=
  ⟨some true,.checks (ps.map (fun i => (i,some (p i))))⟩

theorem all_tests (r : Relation) (ps : List Nat) (p : Nat → Bool) (h : 2 ≤ ps.length) :
    Lists.read (.logic r) ps (matchedFacts ps p) =
      ((supports r (if r == .allOf then ps.all p else ps.any p)).map
        (fun a => Verdict.resolved (.test a))).getD .review := by
  have q (yes : Bool) : combine yes (ps.map (fun i => some (p i))) =
      some (if yes then ps.all p else ps.any p) := by
    have eq := JointCondition.filled_tests (ps.map p) yes
    cases yes <;> simpa [List.map_map,Function.comp_def,JointCondition.explicit_groups] using eq
  simp [Lists.read,matchedFacts,Values.positions,Operator.arityOk,h,select,conclusion,
        List.map_map,Function.comp_def,q]

def codes (first n : Nat) := List.range' first n
theorem matching_band (start size posn : Nat) :
    (codes start size).any (· == posn) ↔ start ≤ posn ∧ posn < start+size := by
  simp [codes,List.mem_range']
  constructor
  · rintro ⟨i,hi,e⟩; omega
  · intro h; exact ⟨posn-start,by omega,by omega⟩

def evidenceFor (slots : List (Nat × Bool)) : Evidence :=
  ⟨some true,.checks (slots.map (fun x => (x.1,some x.2)))⟩
theorem concrete_list (r : Relation) (ps : List Nat) (xs : List (Nat × Bool)) (a : 2 ≤ ps.length)
    (h : xs.map Prod.fst = ps) :
    Lists.read (.logic r) ps (evidenceFor xs) =
     ((supports r (if r == .allOf then xs.all Prod.snd else xs.any Prod.snd)).map
         (fun a => Verdict.resolved (.test a))).getD .review := by
  have w (b : Bool) := JointCondition.filled_tests (xs.map Prod.snd) b
  have q (b : Bool) : combine b (xs.map (fun y => some y.2)) =
      some (if b then xs.all Prod.snd else xs.any Prod.snd) := by
    have l := w b
    cases b <;> simpa [Function.comp_def,JointCondition.explicit_groups] using l
  simp [Lists.read,evidenceFor,h,Values.positions,Operator.arityOk,a,select,conclusion,
        List.map_map,Function.comp_def,q]

macro "evaluate_group" : tactic =>
  `(tactic| (rw [concrete_list _ _ _ (by decide) (by rfl)]
             simp [supports]))
end TaxLaw.OrdinaryBase
