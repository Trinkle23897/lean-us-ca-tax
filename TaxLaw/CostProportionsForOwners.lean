import TaxLaw.RefinersAndNewOwners
namespace TaxLaw.ExchangeGainLaw
open Lean
open Disposition (Reinvestment EmployeeSale Jurisdiction)
def validFunds (p : Reinvestment) :=
 p.bought.valid && p.activeFractionPPM≤1000000 && p.adjustedPassiveLastYear≤p.receiptsLastYear
def qualifiedUse (q : Reinvestment) :=
 if validFunds q then some (Disposition.operatingSecurity q) else none
theorem operating_assets (p : Reinvestment) (v : Bool) :
 qualifiedUse p=some v ↔ validFunds p ∧
 (v=true ↔ p.domesticNongovernmentSecurity165g2 ∧ ¬p.sameIssuerOrParentSubsidiaryGroup ∧
     4*p.adjustedPassiveLastYear≤p.receiptsLastYear ∧ (p.activeFractionPPM>500000 ∨ p.bank581OrInsuranceL)) := by
 cases v <;> simp [qualifiedUse,Disposition.operatingSecurity] <;>grind

def costsOf (s : EmployeeSale) := s.purchases.map fun p =>
 if Disposition.operatingSecurity p && (Disposition.minus3 s.transferred).stamp≤p.bought.stamp &&
       p.bought.stamp≤(ISO.afterMonths s.transferred 12).stamp then p.cost else 0

/-- One common denominator for all dollar basis reductions.
    An ineligible or zero-cost lot gets zero reduction. -/
structure Reductions where
 recognized : Nat
 delayed : Nat
 denominator : Nat
 lowerBy : List Nat
 deriving DecidableEq,Repr,ToJson
def reductions (gain delayed : Nat) (cost : List Nat) : Reductions :=
 ⟨gain-delayed,delayed,max 1 cost.sum,cost.map (·*delayed)⟩
theorem fractions_cover (gain delayed : Nat) (xs : List Nat) (t : delayed≤gain) (c : delayed≤xs.sum) :
 let z:=reductions gain delayed xs
 z.delayed+z.recognized=gain ∧ 0<z.denominator ∧ z.lowerBy.sum=z.delayed*z.denominator ∧
 ∀ x∈xs,x*z.delayed≤x*z.denominator := by
 have k:∀ ys:List Nat,(ys.map (·*delayed)).sum=ys.sum*delayed:=by
   intro ys; induction ys with
   | nil=>simp
   | cons a rest ih=>simp [Nat.add_mul,ih]
 simp only [reductions,k];refine ⟨by omega,by omega,?_,?_⟩
 · by_cases b:xs.sum=0
   · have h:delayed=0:=by omega
     simp [h]
   · have h:max 1 xs.sum=xs.sum:=by omega
     rw [h,Nat.mul_comm]
 · intro x _;apply Nat.mul_le_mul_left;omega

def timing (j : Jurisdiction) (x : EmployeeSale) :=
 Disposition.withinReplacementScope j x &&
 (Disposition.minus3 x.transferred).valid && (ISO.afterMonths x.transferred 12).valid &&
    x.purchases.all validFunds
def delayed (j : Jurisdiction) (x : EmployeeSale) :=
 if Disposition.esop j x then Roll.postpone x.longGain x.proceeds (costsOf x).sum else 0
def purchases (j : Jurisdiction) (x : EmployeeSale) :=
 if reliable x && timing j x then some (reductions x.longGain (delayed j x) (costsOf x)) else none
def ProperShares (j : Jurisdiction) (x : EmployeeSale) (v : Reductions) :=
 reliable x ∧ timing j x ∧ v.recognized+v.delayed=x.longGain ∧
 (Conditions j x → v.recognized=min x.longGain (x.proceeds-(costsOf x).sum)) ∧
 (¬Conditions j x → v.delayed=0) ∧
 v.denominator=max 1 (costsOf x).sum ∧ v.lowerBy=(costsOf x).map (·*v.delayed) ∧
 v.lowerBy.sum=v.delayed*v.denominator
theorem recognized_and_reduced (j : Jurisdiction) (x : EmployeeSale) (v : Reductions) :
 purchases j x=some v ↔ ProperShares j x v := by
 have h:reliable x → (Disposition.esop j x ↔ Conditions j x) := fun t=>
      ((ownership_as_of_sale j x _).mp (show eligible j x=some (Disposition.esop j x) by simp [eligible,t])).2
 by_cases k:reliable x ∧ timing j x
 · have le:x.longGain≤x.proceeds:=by simp [reliable] at k;grind
   have n:delayed j x≤x.longGain ∧ delayed j x≤(costsOf x).sum:=by
      unfold delayed Roll.postpone; split <;>omega
   have q:=fractions_cover x.longGain (delayed j x) (costsOf x) n.1 n.2
   have z:=h k.1
   rcases v with ⟨a,b,c,ls⟩
   simp only [purchases,ProperShares,k.1,k.2,Bool.and_self,ite_true,Option.some.injEq,reductions,
              Reductions.mk.injEq, true_and] at *
   grind [delayed, Roll.postpone]
 · simp [purchases, ProperShares, k];grind
end TaxLaw.ExchangeGainLaw
