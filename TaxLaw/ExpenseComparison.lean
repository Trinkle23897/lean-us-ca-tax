import TaxLaw.QualifyingProvider
namespace TaxLaw.ParentLaw
open Lean
open PersonalCredit TaxCode.Individual
theorem federal_ceiling (x : CareBill) (p : Nat) :
    D.cdccExpenses x.persons p x.excludedBenefits x.earned x.spouseEarned (x.effectiveFiling == .mfj) =
      baseCare x p := by
  unfold D.cdccExpenses D.cdccDollarLimit D.pos baseCare
  dsimp only
  by_cases k : x.effectiveFiling = .mfj <;> simp [k] <;> omega
theorem care_worksheet_match (x : CareBill) (ca : Bool) :
    calculated ca x (allowedCost ca x) = if ca then stateCare x else earnedCare x := by
  have rounding (r p : Int) : roundDollar (r*p) 100 = California.percent r p := by
    unfold roundDollar California.percent California.nearest
    omega
  have pct : D.cdccPercent2025 x.federalAGI = creditRate false ⟨⟨2025,1,1⟩,x.effectiveFiling,x.federalAGI⟩ := by
    unfold D.cdccPercent2025 creditRate D.ceilDiv D.pos; simp; omega
  cases ca
  · by_cases t : x.effectiveFiling = .mfs <;>
      simp only [calculated,Bool.false_eq_true,Bool.false_and,Bool.or_false,earnedCare,
                 D.cdcc2025,beq_iff_eq,↓reduceIte,t, federal_ceiling,rounding,pct]
  · by_cases t : x.effectiveFiling = .mfs
    · simp [t,calculated,stateCare]
    · by_cases high : x.federalAGI > 100000
      · simp [high,t,stateCare,California.careCredit,calculated]
      · by_cases jointly : x.effectiveFiling = .mfj <;>
          simp [calculated,stateCare,California.careCredit,caCareInput,creditRate,
                California.pos,baseCare,share,high,jointly,t]
theorem recognized_care (ca : Bool) (x : CareBill) (n : Int) (amount : tentativeCare ca x = some n) :
    n = (if ca then stateCare x else earnedCare x) := by
  unfold tentativeCare actualCosts at amount
  split at amount <;> simp [care_worksheet_match] at amount
  exact amount.symm
end TaxLaw.ParentLaw
