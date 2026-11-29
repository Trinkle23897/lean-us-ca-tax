import TaxLaw.OldBalancesAndSales
namespace TaxLaw.CarryLaw
open Lean
def ActiveClaim (x : OperatingShares) (v : ShareResult) :=
 let b:=x.items
 let n:=Loss.threshold b.joint
 ExcessReturns x v ∧
 Gives .earlier461 (.limit b) (.limit v.excessUS) ∧ Gives .timing (.limit b) (.limit v.excessUS) ∧
 Gives .timing (.cutoff (2025,b.joint)) (.cutoff n) ∧
 Gives .split (.limit b) (.limit v.excessCA) ∧ Gives .split (.cutoff (2025,b.joint)) (.cutoff n) ∧
 v.excessUS.currentNotAllowed≤v.excessCA.currentNotAllowed ∧
 v.excessUS.leavesAsNOL=v.excessUS.currentNotAllowed ∧ v.excessCA.leavesAsNOL=0 ∧
 v.owner.california.worldAGI-v.owner.federal.line.agi=
 (v.excessCA.leavesAsExcess:Int)-v.excessUS.leavesAsNOL
theorem documentArea (x : OperatingShares) (v : ShareResult) (ok : activeLoss x=.ok v) :
 ActiveClaim x v := by
 have m:=(two_states _ _).mp ok
 obtain ⟨total,bound,_,u,c,c'⟩:=only_disallowance _ _ m
 refine ⟨m,?_,?_,?_,?_,?_,bound,u,c,by omega⟩
 · rw [entered];exact liftRule _ m.2.1
 · rw [entered];exact liftRule _ m.2.1
 · rw [entered];rfl
 · rw [entered];exact liftRule _ m.2.2.1
 · rw [entered];rfl
def edition (c old : Bool) : Code :=
 if c then if old then .pastCo else .companies
 else if old then .pastPI else .personal
-- Check the numbered headings, not just the arithmetic. Keep
-- every UTF-8 byte following the ASCII parentheses and digit,
-- including references. ASCII 40 and 41 delimit the label.
def shifted (old current : Code) (atIndex : Nat) (fromLabel toLabel : Char) :=
 let before:=(old.words[atIndex]?.getD "").toByteArray.data.toList
 let now:=(current.words[atIndex+2]?.getD "").toByteArray.data.toList
 before.take 3=[40,fromLabel.toNat.toUInt8,41] ∧ now.take 3=[40,toLabel.toNat.toUInt8,41] ∧
 before.drop 3=now.drop 3
def ParagraphShift (c : Bool) :=
 let a:=edition c true
 let b:=edition c false
 shifted a b 8 '2' '3' ∧ shifted a b 14 '3' '4' ∧ shifted a b 21 '5' '6' ∧
 b.words[9]?=some "(2) Section 172(b)(2)(C) of the Internal Revenue Code shall not apply."
set_option maxHeartbeats 320000 in
set_option maxRecDepth 8000 in
theorem numbering_changed (c : Bool) : ParagraphShift c := by
 cases c <;> exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
def UnresolvedInNew (c : Bool) (x : Firms) (v : Classes) :=
 ParagraphShift c ∧ Gives (edition c true) (.full x) (.full v) ∧
 (∀ a, ¬ Gives (edition c false) (.full x) a)
theorem checkNumber (c : Bool) (x : Firms) (v : Classes)
   (h : splitFirms true x=some v) (multi : x.moreThanOneQualifying) :
 UnresolvedInNew c x v := by
 have z:=require_interpretation x multi
 refine ⟨numbering_changed c,?_,?_⟩
 · cases c <;>rw [entered] <;>exact liftRule _ h
 · intro a; cases c <;>rw [entered] <;>
    change ¬ (splitFirms false x).map Reply.full=some a <;> simp [z]
end TaxLaw.CarryLaw
