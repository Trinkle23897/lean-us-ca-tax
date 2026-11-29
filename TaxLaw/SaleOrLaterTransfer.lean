import TaxLaw.CostProportionsForOwners
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (ESOPExit)
open California (Date)
deriving instance Repr,ToJson,FromJson for ESOPExit
def triggered : ESOPExit → Prop
 | .sale=>True | .deemedSale q=>q | .reorganization368 c b=>c ∧ b | _=>False
def recovered (x : ESOPExit × Nat × Nat) := Disposition.recaptureESOP x.1 x.2.1 x.2.2
theorem lower_bound_recovery (q : ESOPExit × Nat × Nat) (v : Nat) :
 some (recovered q)=some v ↔ (triggered q.1 → v=min q.2.1 q.2.2) ∧ (¬triggered q.1 → v=0) := by
 rcases q with ⟨k,a,b⟩;cases k <;>simp [recovered,triggered,Disposition.recaptureESOP] <;>grind
def minimumEnd (q : Nat × Date) :=
 let d:=ISO.afterMonths q.2 q.1
 if q.2.valid && d.valid then some d else none
theorem count_from_notice (q : Nat × Date) (v : Date) :
 minimumEnd q=some v ↔ q.2.valid ∧ v.valid ∧ v=ISO.afterMonths q.2 q.1 := by
 simp [minimumEnd];grind
def notifyPlan (j : Disposition.Jurisdiction) (q : Date) := minimumEnd (Disposition.planMonths j,q)
theorem assessment_for_plan (j : Disposition.Jurisdiction) (q : Date) (v : Date) :
 notifyPlan j q=some v ↔ q.valid ∧ v.valid ∧
    v=ISO.afterMonths q (if j=.federal then 36 else 48) := by
 unfold notifyPlan;rw [count_from_notice]
 cases j <;>rfl
theorem state_notice_controls :
 let d:Date:=⟨2026,5,21⟩
 notifyPlan .federal d=some ⟨2029,5,21⟩ ∧ notifyPlan .individualCA d=some ⟨2030,5,21⟩ ∧
 notifyPlan .companyCA d=some ⟨2030,5,21⟩ := by decide +kernel

/-- The pre-2028 sales rule is in the present main text. The S
    corporation change is in Pub L 117–328 Div T §114. RTC
    §18042(c) uses year of return, not just date of sale. -/
def stateYear (x : Nat) :=
 (decide (x≥1995),decide (1998≤x ∧ x<2028),decide (x≥2028))
theorem periods_for_employee_stock (x : Nat) (v : Bool × Bool × Bool) :
 some (stateYear x)=some v ↔ (v.1=true ↔ x≥1995) ∧
   (v.2.1=true ↔ 1998≤x ∧ x<2028) ∧ (v.2.2=true ↔ x≥2028) := by
 rcases v with ⟨a,b,c⟩;simp [stateYear];grind
structure FutureElection where
 start : Date
 sold : Date
 otherwiseQualifiedS : Bool
 proceeds : Nat
 electedProceeds : Nat
 properlyAllocatedBasis : Nat
 totalGain : Nat
 replacementCost : Nat
 deriving Repr,ToJson,FromJson
def postCut (ca : Bool) (p : FutureElection) :=
 p.otherwiseQualifiedS && (if ca then p.start.year≥2028 else p.sold.year≥2028)
def reliableS (p : FutureElection) :=
 p.start.valid && p.sold.valid && p.start.stamp≤p.sold.stamp && p.sold.stamp<p.start.stamp+10000 &&
    10*p.electedProceeds≤p.proceeds && p.totalGain≤p.proceeds &&
    p.electedProceeds-p.properlyAllocatedBasis≤p.totalGain
def forS (ca : Bool) (p : FutureElection) :=
 let delay:=Roll.postpone (p.electedProceeds-p.properlyAllocatedBasis) p.electedProceeds p.replacementCost
 if reliableS p then some (if postCut ca p then delay else 0) else none
theorem limited_to_tenth (ca : Bool) (x : FutureElection) (n : Nat) :
 forS ca x=some n ↔ reliableS x ∧ 10*n≤x.proceeds ∧ n≤x.totalGain ∧
     n=(if postCut ca x then min x.electedProceeds x.replacementCost-x.properlyAllocatedBasis else 0) := by
 simp only [forS,Roll.postpone]
 have h:reliableS x → 10*x.electedProceeds≤x.proceeds ∧ x.electedProceeds-x.properlyAllocatedBasis≤x.totalGain:=by
   simp [reliableS];grind
 grind
def firstS : FutureElection :=
 ⟨⟨2027,10,1⟩,⟨2028,1,12⟩,true,400000,40000,15000,250000,33000⟩
end TaxLaw.ExchangeGainLaw
