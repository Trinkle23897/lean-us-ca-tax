import TaxLaw.DebtsRegister
namespace TaxLaw.ExclusionLaw
open Lean
set_option maxHeartbeats 1600000
def educationCodes : List Code :=
 [.educationAccount,.stateTuition,.disabilityAccount,.stateDisability,.savingsBond,.placementBenefit,.placementCredit,.statePlacement]
def formerCodes : List Code :=
 [.debt2025,.fringe2025,.openingYear,.existingDisability,.agencyBefore]
def appliedTuition (ca : Bool) (q : TuitionClaim) := Savings.allowed ca q.school.date (classAllowance q.school)
def SchoolSide (q : TuitionClaim) (ca : Bool) (t : Savings.Charge) : Prop :=
 let c:=if ca then Code.stateTuition else .educationAccount
 Gives c (.kinds529 q.account) (.kinds529 (if ca then .caPITandCorporationsExcept23731 else .federalExcept511Not514debt)) ∧
 Gives c (.schoolShare (thisClass q)) (.schoolShare t) ∧
 Gives c (.classroom q.school) (.classroom (appliedTuition ca q)) ∧
 t.qualifying=min q.payment.total (appliedTuition ca q) ∧
 (ca=false → q.payment.date.stamp≤20250704 →
    Gives .openingYear (.kBefore q.school) (.kBefore (appliedTuition ca q)))
def SchoolReturns (q : TuitionClaim) (v : Savings.Result) : Prop :=
 SchoolSide q false v.federal ∧ SchoolSide q true v.california ∧
 v.owner.netTax=v.owner.federal.line.netTax+v.owner.california.netTax
theorem school_line (q : TuitionClaim) (ca : Bool) (t : Savings.Charge)
 (a : Qualifies529 q.account) (d : q.school.date=q.payment.date)
 (s : chargeSchool ca (thisClass q)=some t) : SchoolSide q ca t := by
 obtain ⟨m,f⟩:=(on_earnings _ _ _).mp s
 have l : q.school.date.valid ∧ q.school.date.year=2025 ∧ q.school.cashUsedInOtherPlansThisYear≤10000 := by
   simp [Savings.valid,Savings.factsOk,California.Date.valid2025,thisClass,classAllowance,←d] at m; grind
 have b:=connects_2025 ca q.school l.1 l.2.1 l.2.2
 refine ⟨?_,?_,?_,?_,?_⟩
 · rw [entered]
   have x : planTax ca q.account=some (if ca then .caPITandCorporationsExcept23731 else .federalExcept511Not514debt) := by
     simp [planTax,offered_plan,a]
   cases ca <;> exact liftRule Reply.kinds529 x
 · rw [entered]
   cases ca <;> exact liftRule Reply.schoolShare s
 · rw [entered]
   cases ca <;> exact liftRule Reply.classroom b
 · simpa [thisClass,appliedTuition,d] using f.1
 · intro no day
   subst ca
   rw [entered]
   have h : beforeExpansion q.school=some (appliedTuition false q) := by
     rw [beforeExpansion,ite_eq_left ⟨l.2.1,by rwa [d]⟩]
     exact b
   exact liftRule Reply.kBefore h
theorem class_rules (q : TuitionClaim) (v : Savings.Result) (h : classReturn q=.ok v) :
 SchoolReturns q v := by
 obtain ⟨a,d,b,c,t⟩:=both_draws q v h
 exact ⟨school_line q false _ a d b,school_line q true _ a d c,t⟩
end TaxLaw.ExclusionLaw
