import TaxLaw.ProtectedRules
namespace TaxLaw.ProtectedLaw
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

def lifeCodes : List Code := [.insurance,.companyLife,.adjustedEarnings]
def CompanyClaims (x : InsuredFirm) (v : InsurerPaid) : Prop :=
 CompanyWithPolicy x v ∧
 Gives .insurance (.death x.policy) (.death v.usReceipt) ∧
 Gives .companyLife (.death x.policy) (.death v.caReceipt) ∧
 Gives .adjustedEarnings (.ace (taxesOnLife x v.caReceipt)) (.ace v.aceAddBack) ∧
 Gives .preTcja (.ace (taxesOnLife x v.caReceipt)) (.ace v.aceAddBack)
theorem insurance_claims (x : InsuredFirm) (v : InsurerPaid) (t : deathReturn x=.ok v) :
 CompanyClaims x v := by
 have h:=both_income_bases x v t
 simp only [CompanyClaims,entered]
 refine ⟨h,liftRule _ h.1,liftRule _ h.2.1,?_,?_⟩ <;> rw [←h.2.2.1] <;> rfl

def awardCodes : List Code := [.compensation,.priorBenefits,.stateBenefits]
def RecoveredInBoth (x : Recoveries) (v : HealthPay.Award) : Prop :=
 InjuryReturn x v ∧ ∀ ca, let q:=injuryItem ca x;let t:=history ca x
 Gives .compensation (.harm q)
   (.harm (HealthPay.section104 q,q.under111,if ca then v.stateTaxable else v.federalTaxable)) ∧
 Gives (if ca then .stateBenefits else .priorBenefits) (.priorYear t) (.priorYear (SALT.benefited (toBenefit t))) ∧
 Gives .priorBenefits (.recovered (.deduction (toBenefit t))) (.recovered (.excluded q.under111))
theorem matched_bills (x : Recoveries) (v : HealthPay.Award) (r : medicalReturn x=.ok v) :
 RecoveredInBoth x v := by
 have h:=recovered_in_each x v r
 refine ⟨h,?_⟩
 intro ca
 obtain ⟨ok,valid,k⟩:=h.1 ca
 have a : recovery104 (injuryItem ca x)=some (HealthPay.section104 (injuryItem ca x),
     (injuryItem ca x).under111,if ca then v.stateTaxable else v.federalTaxable) := by
     simp [recovery104,valid,k]
 have b : reduction (history ca x)=some (SALT.benefited (toBenefit (history ca x))) := by
    simp [validHistory,reduction] at ok
    unfold reduction;grind
 have c:= (either_effect (.deduction (toBenefit (history ca x))) (.excluded (injuryItem ca x).under111)).mpr rfl
 simp only [entered]
 refine ⟨liftRule _ a,?_,liftRule _ c⟩
 cases ca <;> exact liftRule _ b
end TaxLaw.ProtectedLaw
