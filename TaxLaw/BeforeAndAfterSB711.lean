import TaxLaw.FilingFromAnSElection
namespace TaxLaw.SubSLaw
open Lean
def VersionsOfS (x : OldCash) (d : Nat × Nat) :=
 consequence (ask .pastC (.lateCash x))=.review ∧
 Gives .caChoice (.lateCash x) (.lateCash ⟨1,0,0,0,x.cashAmount⟩) ∧
 Gives .pastBuilt (.prior d) (.prior (true,(oldYears d).2)) ∧
 Gives .caBuilt (.prior d) (.prior (oldYears d)) ∧
 Gives .adopted (.adopt (1373,none)) (.adopt .disapplied) ∧
 Gives .adopted (.adopt (1379,none)) (.adopt .disapplied)
theorem followingChapter231 (x : OldCash) (d : Nat × Nat) : VersionsOfS x d := by
 refine ⟨rfl,?_,?_,?_,?_,?_⟩
 · rw [entered]
   have v:afterYears true x=some ⟨1,0,0,0,x.cashAmount⟩:=by simp [afterYears,qualifiedDistribution]
   exact liftRule Reply.lateCash v
 · rw [entered];rfl
 · rw [entered];rfl
 · rw [entered];rfl
 · rw [entered];rfl
theorem change_in_text :
 Code.pastC.words.length=5 ∧ Code.caChoice.words.length=6 ∧
 Code.pastBuilt.words.length=8 ∧ Code.caBuilt.words.length=9 ∧
 Code.pastBuilt.words[3]?=Code.caBuilt.words[3]? ∧
 Code.pastBuilt.words[6]?=Code.caBuilt.words[6]? :=
 ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end TaxLaw.SubSLaw
