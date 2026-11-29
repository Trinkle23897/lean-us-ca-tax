import TaxLaw.PercentagePersonal
import TaxLaw.BaseYear
import TaxLaw.RollExtension
namespace TaxLaw.Portion
open Lean
open Quoted
open California.Property

-- The two percentages in §93(b) are *assessment ratios*. At
-- full assessment the rate equivalent to four dollars per one
-- hundred on a quarter-value assessment is one percent.
theorem full_assessment (p : RealProperty) :
    let r := CountyCharge.secured p
    let b := r.taxableCents
    interpret (.percentage ⟨.digits 25 0,""⟩) (some true) (observed 1 4 b) =
      component 25 100 b ∧
    interpret (.percentage ⟨.digits 100 0,""⟩) (some true) (observed 1 1 b) =
      component 100 100 b ∧
    r.basicCents = 4*(25*b)/(100*100) ∧ r.basicCents = b/100 ∧
    r.totalCents = b*(10000+p.approvedDebtRatePPM)/1000000 + p.directAssessmentCents := by
  refine ⟨scalar (by decide) rfl (by decide) rfl,scalar (by decide) rfl (by decide) rfl,
    ?_,?_,(CountyCharge.roll_amount p).1⟩ <;>
    simp only [CountyCharge.secured,CountyCharge.enter,CountyCharge.truncate,LevyAuthority.rollCents,
               LevyAuthority.localCents,Bool.false_eq_true,↓reduceIte] <;> omega

theorem cannot_exceed (x : BaseYear.Annual) (a b : Nat) (used : BaseYear.multiplier x = some (a,b)) :
    interpret (.percentage ⟨.digits 2 0,"exceed"⟩) (some true) (observed 2 100 b (some (a-b))) =
      component 2 100 b (some false) := by
  have h := BaseYear.inflation_ceiling _ _ _ used
  rw [tester (.digits 2 0) "exceed" b (a-b) 2 100 (by decide) rfl .gt (by decide) (by decide)]
  have no : ¬(↑(a-b):Int)*↑(100:Nat) > ↑(2:Nat)*(↑b:Int) := by omega
  simp only [California.Statute.Comparison.test,no,decide_false]

def october : BaseYear.Annual := ⟨20250701,.october,335150,343575⟩

theorem assessment_2025 (prior market : Nat) :
    interpret (.percentage ⟨.words .oneThousandth,""⟩) (some true) (observed 1 100000 100000) =
      component 1 100000 100000 ∧
    BaseYear.multiplier october = some (102000,100000) ∧
    interpret (.percentage ⟨.digits 2 0,"exceed"⟩) (some true) (observed 2 100 100000 (some 2514)) =
      component 2 100 100000 (some true) ∧
    (BaseYear.inflate (100*prior) october).map (min (100*market)) =
      some (assessedCents (.continuing prior 0) market) ∧
    assessedCents (.continuing prior 0) market = min (102*prior) (100*market) := by
  exact ⟨rfl,rfl,rfl,BaseYear.from_the_base ..,rfl⟩
end TaxLaw.Portion
