import TaxLaw.DesignAndStockLoss
namespace TaxLaw.AssetCharacterLaw
open Lean
def Computed (p : Invention) (v : Return) : Prop :=
 scope p ∧ entry false p=some v.us ∧ entry true p=some v.ca ∧
 receipts p v.us v.ca=.ok v.owner ∧ checkedIncome p v.us v.ca v.owner
theorem accounting (p : Invention) (v : Return) : invention p=.ok v ↔ Computed p v := by
 constructor
 · intro ok
   unfold invention at ok
   dsimp only at ok
   cases g:scope p <;> simp only [g,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte] at ok
   · cases ok
   cases u:entry false p <;>simp only [u] at ok
   · cases ok
   cases c:entry true p <;>simp only [c] at ok
   · cases ok
   rename_i a b
   cases e:receipts p a b <;>simp only [e,Bind.bind,Except.bind] at ok
   · cases ok
   split at ok
   · cases ok
   cases ok
   simp_all [Computed]
 · rintro ⟨s,u,c,t,h⟩
   simp only [invention,s,u,c,t,h,Bind.bind,Except.bind,Bool.not_true,Bool.false_eq_true,↓reduceIte]
   rfl

def Compared (p : Invention) (v : Return) (b : Bool) :=
 patentRule p=some b ∧ v.us=put p (!p.createdOrReferenceBasis) b ∧ v.ca=put p true b ∧
 v.owner.federal.line.agi-v.owner.california.worldAGI=(newLoss p b:Int) ∧
 ∃ a, ending v.owner=some a ∧ a.california=p.unrelatedShortStockLoss-value p-3000 ∧
      a.federal.long=0 ∧ a.federal.short=(a.california:Int)+newLoss p b
theorem same_difference (p : Invention) (v : Return) (ok : invention p=.ok v) :
 ∃ b, Compared p v b := by
 obtain ⟨_,x,y,_,s⟩:=(accounting ..).mp ok
 obtain ⟨b,h,u⟩:=(rule_before_rate ..).mp x
 obtain ⟨b',f,c⟩:=(rule_before_rate ..).mp y
 have k:b'=b:=Option.some.inj (f.symm.trans h)
 subst b'
 simp only [Bool.false_or,Bool.true_or] at u c
 have delta:=offset_limit p b
 have ⟨j,t⟩:=carry_for_each p b
 rw [←u,←c] at delta j
 rw [←c] at t
 cases e:ending v.owner <;>simp [checkedIncome,e] at s
 rename_i a
 refine ⟨b,h,u,c,?_,a,e,?_,?_,?_⟩ <;>omega

set_option synthInstance.maxSize 12000 in
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem invention_examples :
 figures (formula true)=some (127000,112000,19547,6171,some (15000,0)) ∧
 figures (formula false)=some (112000,112000,13855,6171,some (0,0)) ∧
 figures (grant 249)=figures (formula false) ∧
 figures (grant 250)=figures (formula true) := by decide +kernel
end TaxLaw.AssetCharacterLaw
