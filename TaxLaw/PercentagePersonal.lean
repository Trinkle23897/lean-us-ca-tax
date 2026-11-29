import TaxLaw.PercentageEntity
import TaxLaw.ListedTaxes
namespace TaxLaw.Portion
open Lean
open Quoted
open TaxCode.Individual

theorem federal_investment (x : Personal.Input) (p : Personal.Prepared) (itemize : Bool)
    (l : Investment.Ledger) (ledger : x.investment = some l) (only : x.otherInvestmentNet = 0) :
    let us := (Personal.federal x p itemize).line
    let m := Investment.adjusted us.agi p.events.excludedWages 0
    let b := min (Investment.net l) (m-A.niitThreshold p.h.filing).toNat
    interpret (.percentage ⟨.digits 38 1,""⟩) (some true) (observed 38 1000 b) =
      component 38 1000 b ∧ us.niit = rounded 38 1000 b := by
  refine ⟨scalar (by decide) rfl (by decide) rfl,?_⟩
  have h := (Lists.investment_on_1040 x p itemize l ledger only).2
  rw [h]; unfold Investment.dollars roundDollar rounded; omega

theorem federal_trust (agi : Int) (deduct nii : Nat) (charitable : Bool) :
    let s := Investment.Subject.trust agi deduct charitable
    let b := min (nii-deduct) (agi-15650).toNat
    interpret (.percentage ⟨.digits 38 1,""⟩) (some (!charitable)) (observed 38 1000 b) =
      (if charitable then .outside else component 38 1000 b) ∧
    Investment.due s nii = if charitable then 0 else (rounded 38 1000 b : Int) := by
  cases charitable
  · refine ⟨scalar (by decide) rfl (by decide) rfl,?_⟩
    simp only [Bool.false_eq_true,↓reduceIte,Investment.due,Investment.base,Investment.exempt,
               Investment.dollars,roundDollar,rounded]
    omega
  · exact ⟨rfl,rfl⟩

-- On 540, determine applicability and threshold separately.
-- The filing status never multiplies this threshold.
theorem behavioral (h : Household) (state : California.Facts) (agi ss : Int) (it : Option Bool) :
    let r := California.individual h state agi ss it
    let b := (r.source.taxable-1000000).toNat
    interpret (.period ⟨.taxable,false,.beginning,⟨.since,⟨2005,1,1⟩⟩,none⟩)
      (some true) (.period (calendarDates .taxable 2025)) = .resolved (.condition true) ∧
    interpret (.threshold ⟨true,"in excess of",1000000⟩)
      (some true) (.threshold (some 1000000) (100*r.source.taxable)) = .resolved (.condition (decide (b > 0))) ∧
    interpret (.percentage ⟨.digits 1 0,""⟩) (some true) (observed 1 100 b) = component 1 100 b ∧
    r.behavioralHealthTax = rounded 1 100 b ∧
    r.totalTax = r.creditsUsed.left+r.amt+(rounded 1 100 b : Int)+r.otherTaxes := by
  refine ⟨by decide +kernel,?_,scalar (by decide) rfl (by decide) rfl,?_⟩
  · simp [interpret,Piece.valid,decideLocal,compareCents,California.Statute.testCents,
          California.Statute.comparison?,California.Statute.Comparison.test]
    omega
  · have z := Imposition.after_credits h state agi ss it
    simp only [rounded,California.behavioralHealth,California.pos] at *; omega
end TaxLaw.Portion
