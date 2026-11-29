import TaxLaw.AgriculturalElection
namespace TaxLaw.ReplacementLaw
open Lean
open Disposition (FarmEvent Payment)
def unpaid (q : Acreage × FarmEvent) :=
 (payOnTime q.1).map (·.map (fun _=>Disposition.payment (f1062 q.1) q.2))
def DebtTiming (f : Acreage) : FarmEvent → Payment → Prop
 | .normal,r=>r=.equalQuartersDueEachReturnUnextended (NetLiability f)
 | .lateAddition,r=>r=.failureDay
 | .deathIndividual,r=>r=.deathYearDue
 | .liquidationCTrustEstateOrBusinessCessationC b,r=>r=if b then .dayBeforePetition else .eventDay
 | .substantialSaleCTrustEstate b a,r=>r=if a then .buyerAssumes else if b then .dayBeforePetition else .eventDay
 | .deficiency n d x,r=> if x then r=.noInstallmentRelief else
      ∃ paid future,r=.deficiencyQuarters paid future ∧ paid=n*d.val ∧ future+paid=n*4
theorem statutory_payment_event (p : Acreage) (e : FarmEvent) (r : Payment) :
 Disposition.payment (f1062 p) e=r ↔ DebtTiming p e r := by
 cases e
 case substantialSaleCTrustEstate b a=>cases a <;>simp [Disposition.payment,DebtTiming,eq_comm]
 case deficiency n d x=>
   have z:(4-d.val)*n+n*d.val=n*4:=by rw [Nat.mul_comm n d.val,←Nat.add_mul,Nat.sub_add_cancel (by have:=d.isLt;omega),Nat.mul_comm]
   cases x <;>simp [Disposition.payment,DebtTiming,eq_comm];grind
 case normal=>
   have k:(f1062 p).netRegularWith-(f1062 p).netRegularExcludingGain=NetLiability p:=by
     simp [f1062,NetLiability];omega
   simp [Disposition.payment,DebtTiming,k,eq_comm]
 all_goals simp [Disposition.payment,DebtTiming,eq_comm]
theorem due_when (x : Acreage × FarmEvent) (v : Option Payment) :
 unpaid x=some v ↔
  (payOnTime x.1=some none ∧ v=none) ∨
  (∃ a r,payOnTime x.1=some (some a) ∧ v=some r ∧ DebtTiming x.1 x.2 r) := by
 simp only [←statutory_payment_event,unpaid]
 cases q:payOnTime x.1 with
 | none=>simp
 | some y=> cases y <;>simp [eq_comm]
theorem effective_and_extensions :
 payOnTime (fieldSale 4)=some none ∧
 payOnTime (fieldSale 5)=some (some ⟨318750,⟨2026,4,15⟩,"next three unextended return dates",false⟩) ∧
 payOnTime {(fieldSale 5) with firstDayNonFarmUseAllowed:=⟨2035,10,31⟩}=some none ∧
 unpaid (fieldSale 5,.deficiency 203 3 false)=some (some (.deficiencyQuarters 609 203)) := by decide +kernel
end TaxLaw.ReplacementLaw
