import TaxLaw.ReceiptRules
namespace TaxLaw.ReceiptsLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl

def supportCode (payer ca : Bool) : Code :=
 if ca then (if payer then .deduction else .received)
 else if payer then .oldCost else .oldIncome
def lineRules (x : Divorce) (b : Bool) (y : Bill) : Prop :=
 Gives (supportCode b false) (.recapture (forSpouse x b)) (.recapture y.federalSupport) ∧
 Gives (supportCode b true) (.recapture (forSpouse x b)) (.recapture y.stateSupport) ∧
 Gives .security (.social (socialQuery x b)) (.social y.taxableSocialSecurityUS) ∧
 Gives .noSocial (.social (socialQuery x b)) (.social 0) ∧
 Gives .insurance (.job (job (userFor x b))) (.job (userFor x b).statutoryUnemployment) ∧
 Gives .noUnemployment (.job (job (userFor x b))) (.job 0) ∧
 y.combined=y.federalNet+y.stateNet
theorem use_in_both_states (x : Divorce) (b : Bool) (u : acceptedPair x) :
 lineRules x b (computeOne x b) := by
 obtain ⟨_,a,g,t,z,r⟩ := on_either_side x b u
 have k (ca : Bool) : Gives (supportCode b ca) (.recapture (forSpouse x b)) (.recapture (alimony x b ca)) := by
   rw [entered]
   have h := liftRule Reply.recapture (a ca)
   cases b <;> cases ca <;> exact h
 refine ⟨k false,k true,?_,?_,?_,?_,rfl⟩ <;> rw [entered]
 · exact liftRule Reply.social z
 · exact liftRule Reply.social r
 · exact liftRule Reply.job g
 · exact liftRule Reply.job t

def taxRules (v : Bill) :=
 ParentLaw.Gives .individualTax (.ordinary ⟨.single,v.federalTaxable.toNat⟩) (.ordinary v.federalNet) ∧
 ∃ rate, Assess.Gives .incomeTax (.rates (.individual .single v.caTaxable.toNat none))
                             (.rates (.regularDollars rate)) ∧ v.stateNet=max 0 (rate-153)
theorem taxes_each_year (x : Divorce) (b : Bool) : taxRules (computeOne x b) := by
 unfold taxRules
 have t (n : Int) : (↑(max 0 n).toNat : Int) = max 0 n := by omega
 constructor
 · rw [ParentLaw.entered]
   change some (ParentLaw.Reply.ordinary (TaxCode.Individual.C.line16Tax .single
      (max 0 (usAGI x b-15750)).toNat)) = some (.ordinary (TaxCode.Individual.C.line16Tax .single (max 0 (usAGI x b-15750))))
   rw [t]
 · refine ⟨California.regularTax .single (max 0 (caAGI x b-5706)),?_,rfl⟩
   rw [Assess.accepted]; refine ⟨_,?_,rfl⟩
   apply (Assess.ruling_by_branch _ _).mp
   dsimp only [computeOne]
   rw [← t (caAGI x b-5706)]
   simp only [Int.toNat_natCast]
   rfl

def supportCodes : List Code := [.insurance,.security,.inclusion,.noUnemployment,.noSocial,.received,.deduction]
def oldCodes : List Code := [.oldIncome,.oldCost]
def FamilyTotal (x : Divorce) (v : Report) :=
 HasBill x true v.payer ∧ HasBill x false v.payee ∧
 lineRules x true v.payer ∧ lineRules x false v.payee ∧ taxRules v.payer ∧ taxRules v.payee ∧
 v.payer.caAGI+v.payee.caAGI=x.payer.w2+x.payee.w2 ∧
 v.payer.federalAGI+v.payee.federalAGI=v.payer.caAGI+v.payee.caAGI+
   x.payer.statutoryUnemployment+x.payee.statutoryUnemployment+
     v.payer.taxableSocialSecurityUS+v.payee.taxableSocialSecurityUS ∧
 v.sumOfSeparateNetTaxes=v.payer.combined+v.payee.combined
theorem reported_and_matched (x : Divorce) (v : Report) (yes : compareExes x = .ok v) :
 FamilyTotal x v := by
 obtain ⟨g,h,k,a,b,total⟩ := (spouses_separately x v).mp yes
 obtain ⟨ca,us⟩ := across_returns x v yes
 exact ⟨h,k,a.symm ▸ use_in_both_states x true g,b.symm ▸ use_in_both_states x false g,
        a.symm ▸ taxes_each_year x true,b.symm ▸ taxes_each_year x false,ca,us,total⟩
end TaxLaw.ReceiptsLaw
