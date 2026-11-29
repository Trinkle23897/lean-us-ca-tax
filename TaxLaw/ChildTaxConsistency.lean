import TaxLaw.ClaimOrdering
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual
theorem either_alone (x : Children) (eligible : x.qualifyingCTC = 0 ∨ x.qualifyingODC = 0) :
   childAmount x = some (used x,actc x) := by
   have h : printedChild x = actc x := by
     unfold printedChild actc
     cases x.elect911
     · simp only [Bool.false_eq_true,↓reduceIte]
       rcases eligible with k | m
       · have a := D.ctc_bounds x.status x.modifiedAGI (counts x) (by simp [counts]) (by simp [counts])
         have y : 0 ≤ D.actcEarnedAmount (counts x) x.earned x.socialSecurityTaxes x.eicAllowed := by
           rw [alternative_payroll_base];unfold limitedEarned;omega
         simp only [D.actcForm,D.actcStatute,D.actcCapA,D.ctcNonrefundable,D.pos,counts,k,
             D.actcPerChildCap,Int.natCast_zero,Int.mul_zero,Bool.false_eq_true,↓reduceIte] at *
         omega
       · simp only [counts,m,Int.natCast_zero]
         exact (D.actc_statute_eq_form_no_others ..).symm
     · simp [D.actcStatute]
   simp [childAmount,h]
theorem no_mixed_credit (x : FamilyYear) (b : Bool) :
  let v := childFor x b
  childAmount v = some (used v,actc v) := by
   have h := exactly_one x
   dsimp only at h ⊢
   apply either_alone
   cases b <;> omega
theorem maximum_one_claim (x : FamilyYear) :
    let c := childFor x true
    let d := childFor x false
    used c + actc c + used d + actc d ≤ 2200 ∧ actc c + actc d ≤ 1700 := by
  let k := fun b => childFor x b
  have g (b : Bool) : used (k b) + actc (k b) ≤ 2200*(k b).qualifyingCTC + 500*(k b).qualifyingODC ∧
                         actc (k b) ≤ 1700*(k b).qualifyingCTC := by
     have a := not_more_than_credit (k b) _ (no_mixed_credit x b)
     have v := D.ctc_bounds (k b).status (k b).modifiedAGI (counts (k b)) (by simp [counts]) (by simp [counts])
     dsimp only [k,available,counts,D.ctcTentative,D.ctcPerChild,D.odcPerDependent] at *
     omega
  have h := exactly_one x
  have a := g true;have d := g false
  dsimp only [k] at *
  omega
end TaxLaw.ParentLaw
