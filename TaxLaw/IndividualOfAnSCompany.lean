import TaxLaw.RiskAfterDistribution
namespace TaxLaw.SubSLaw
open Lean
def ownerReturn (x : SoleS) : Personal.Input :=
 let first:=QBI.ordinary 1 (profit false x) 0
 let second:=QBI.ordinary 2 (-(ownerRental false x).deducted:Int) 0
 let q:={QBI.empty with columns:=[QBI.asColumn first,QBI.asColumn second]}
 let p:={Loss.zero with age:=40,wagesOneEarner:=x.salary,qbi? :=some q}
 Loss.simpleReturn p (flows false x) (flows true x) (flows false x) (flows true x)
structure TwoFilers where
 federalProfessional : Bool
 californiaFirm : Allowed
 dueByFirm : Nat
 stockAndNote : SmallFirm.Movement
 lossOn1040 : Allowed
 lossOn540 : Allowed
 owner : Personal.Output
 bothTaxpayers : Int
 deriving Repr,ToJson
def checkedLines (x : SoleS) (u : Personal.Output) :=
 u.federal.line.agi==(x.salary:Int)+flows false x &&
 u.california.worldAGI==(x.salary:Int)+flows true x &&
 u.federal.line.seTax==0 && u.netTax==u.federal.line.netTax+u.california.netTax &&
 basisUsed false x==basisUsed true x
def completeYear (x : SoleS) (u : Personal.Output) : TwoFilers :=
 ⟨realty x,rental (activeCompany x),ownLevy x,basisUsed false x,ownerRental false x,
    ownerRental true x,u,u.netTax+ownLevy x⟩
def activeS (x : SoleS) : Except String TwoFilers :=
 if eligibleS x then
   (Personal.calculate (ownerReturn x)).bind fun u =>
    if checkedLines x u then .ok (completeYear x u)
    else .error "Reconcile basis, franchise tax, and both sets of K-1 items."
 else .error "Check election, ownership, compensation, rental participation, basis, risk and scope."
def Scheduled (x : SoleS) (v : TwoFilers) :=
 eligibleS x ∧ Personal.calculate (ownerReturn x)=.ok v.owner ∧ checkedLines x v.owner ∧
 v=completeYear x v.owner
theorem four_filings (x : SoleS) (v : TwoFilers) :
 activeS x=.ok v ↔ Scheduled x v := by
 constructor
 · unfold activeS
   split <;>try simp
   rename_i h
   cases p: Personal.calculate (ownerReturn x) <;>simp only [Except.bind] <;>try simp
   split <;>try simp
   rintro rfl
   exact ⟨h,p,by assumption,rfl⟩
 · rintro ⟨s,p,c,t⟩
   simp only [activeS,s,ite_true,p,Except.bind,c,←t]
def OneCashOwner (x : SoleS) (v : TwoFilers) :=
 Scheduled x v ∧ Deductions (activeCompany x) v.californiaFirm ∧
 ShareDeductions false x ∧ ShareDeductions true x ∧
 v.bothTaxpayers=v.owner.federal.line.netTax+v.owner.california.netTax+v.dueByFirm ∧
 v.owner.california.worldAGI-v.owner.federal.line.agi =
    (v.dueByFirm:Int)+v.lossOn1040.deducted-v.lossOn540.deducted
theorem s_reconciliation (x : SoleS) (v : TwoFilers) (success : activeS x=.ok v) :
 OneCashOwner x v := by
 have p:=(four_filings ..).mp success
 have h:factsComplete x:=by simpa [eligibleS] using ((Bool.and_eq_true_iff.mp p.1).1)
 have f:ownLevy x≤x.businessProfitBeforeFranchise:=by
   simp only [factsComplete,Bool.and_eq_true,decide_eq_true_eq] at h
   omega
 have c:=p.2.2.1
 simp only [checkedLines,Bool.and_eq_true,beq_iff_eq,flows,profit,Bool.false_eq_true,↓reduceIte] at c
 refine ⟨p,?_,three_suspensions _ x h,three_suspensions _ x h,?_⟩
 · rw [p.2.2.2]
   exact (loss_in_order ..).mp rfl
 · rw [p.2.2.2]
   simp only [completeYear]
   omega
def limitedBasis : SoleS := {sProperty 45001 85000 with directLoan:=0}
def lessExposure : SoleS := {sProperty 45001 85000 with companyRisk:=16000}
end TaxLaw.SubSLaw
