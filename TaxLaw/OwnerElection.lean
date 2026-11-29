import TaxLaw.OwnerProfit
import TaxLaw.PercentageModel
namespace TaxLaw.OwnerBill
open Lean
open Quoted
open PassThrough
open California California.Enterprise

def timely (b : SoleBusiness) :=
  b.timelyOriginalReturnElection && 1000 ≤ b.timelyJunePayment && b.priorPte ≤ 2*b.timelyJunePayment

theorem one_election (b : SoleBusiness) :
    electedTax b =
      if b.memberElects then
        if timely b then some (Portion.rounded 93 1000 b.profitBeforeEntityStateTaxes) else none
      else some 0 := by
  unfold electedTax; split <;> try rfl
  have e : entityEligible (requestElection b) := by simp [entityEligible,requestElection]
  have n : ((requestElection b).members.map consentingAmount).sum = b.profitBeforeEntityStateTaxes := by
    simp [requestElection,consentingAmount,eligibleShare]
  rw [elective,e,n]
  simp only [Bool.true_and,pte2025,requestElection,Nat.mul_comm b.timelyJunePayment 2]
  change (if timely b then some (portion b.profitBeforeEntityStateTaxes 930) else none).map Int.toNat = _
  cases timely b <;> simp [portion,nearest,Portion.rounded]
  omega

theorem single_activation (x : Personal.Input) (b : SoleBusiness) (r : Inclusion) (y : Personal.Input)
    (ok : includeBusiness x b = .ok (r,y)) :
    let n := b.profitBeforeEntityStateTaxes
    let gate := b.memberElects && timely b
    interpret (.percentage ⟨.digits 93 1,""⟩) (some gate) (Portion.observed 93 1000 n) =
       (if b.memberElects then Portion.component 93 1000 n else .outside) ∧
    (b.memberElects → timely b) ∧
    y.base.california.claims.pte = if b.memberElects then Portion.rounded 93 1000 n else 0 := by
  have z := shareholder _ _ _ _ ok
  have h := z.2.1
  have credit := z.2.2.2.2.2.2.2
  rw [one_election] at h
  cases k : b.memberElects <;> cases t : timely b <;>
    simp only [k,t,credit,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,
               Option.some.injEq,reduceCtorEq,false_implies,true_and,implies_true] at *
  all_goals first | exact ⟨rfl,h.symm⟩ | exact ⟨Portion.scalar (by decide) rfl (by decide) rfl,h.symm⟩
end TaxLaw.OwnerBill
