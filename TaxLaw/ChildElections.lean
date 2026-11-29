import TaxLaw.MinorTargets
namespace TaxLaw.ChildRates
open Lean
open Taxable

def candidate (s : Election) :=
  covered s.child ∧ s.onlyInterestDividendsIncludingAlaska ∧
    s.estimateInChildNameOr3406 = false ∧ s.properParentElects ∧ 1350 < s.gross ∧ s.gross < 13500

-- A valid election turns off the child's return, shifts investment
-- income and the §57(a)(5) preference, and taxes the second $1,350.
theorem elected (state : Bool) (s : Election) (a : ParentAmounts) :
    elect state s = some a ↔ candidate s ∧
    a = ⟨s.gross - 2700, (if state then 1 else 10)*min 1350 (s.gross-1350),
         s.interestPreference57a5,true⟩ := by
  simp only [elect,candidate,←coverage]; grind

theorem refused (s : Election) :
    elect false s = none ↔ ¬candidate s := by
  simp [elect,candidate,←coverage,and_assoc]

theorem elective_rows (s : Election) :
    tax2025 (.elective s) = .election (elect false s) ∧
    inCalifornia (.elect s) = .parent (elect true s) := ⟨rfl,rfl⟩

-- Subject to the filing test, the eligibility rule on the actual
-- interest-only path agrees with the general statutory election.
def interest (kid : Family.InterestOnly) : Election :=
  let gross := kid.taxableInterest
  let person := {age := kid.age, support := 0, earned911 := 0, student := kid.student,
                 parentAlive := true, filesJoint := kid.jointReturn, taxable := gross-1350,
                 agiOtherThanEarned911 := (gross:Int),distributionFromDisabilityTrust652or662 := 0,
                 directItemsIfItemizing := none : Minor}
  ⟨person,true,gross,kid.estimatedPaymentsOrWithholding,kid.properElectingParent,0⟩

theorem interest_gate (kid : Family.InterestOnly) :
    Family.electable kid = true ↔ kid.requiredToFile ∧ candidate (interest kid) := by
  simp only [candidate,covered,interest,Family.electable]
  grind

theorem interest_forms (kid : Family.InterestOnly) (admitted : Family.electable kid) :
    ∃ u c : ParentAmounts,
      elect false (interest kid) = some u ∧ elect true (interest kid) = some c ∧
      Family.income kid = u.incomeToParent ∧
      Family.addition kid = (u.extraTaxCents+50)/100 ∧
      California.parentElection kid.taxableInterest =
        some ((c.incomeToParent:Int),((c.extraTaxCents:Int)+50)/100) := by
  obtain ⟨_,h⟩ := (interest_gate kid).mp admitted
  refine ⟨_,_,(elected false _ _).mpr ⟨h,rfl⟩,(elected true _ _).mpr ⟨h,rfl⟩,rfl,?_,?_⟩
  · simp only [interest,Family.addition,Bool.false_eq_true,ite_false]
    omega
  · have low : 1350 < kid.taxableInterest := h.2.2.2.2.1
    have high : kid.taxableInterest < 13500 := h.2.2.2.2.2
    simp [California.parentElection,California.pos,California.percent,California.nearest,interest,low,high]
    omega
end TaxLaw.ChildRates
