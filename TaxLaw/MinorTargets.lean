import TaxLaw.StateIncome
namespace TaxLaw.ChildRates
open Lean
open Taxable TaxCode.Individual

-- §1(g)(2). The student's age is the *attained* age. No disability
-- override under §152(c)(3)(B). Equality at half support qualifies.
def covered (m : Minor) : Prop :=
  m.parentAlive ∧ m.filesJoint = false ∧
  (m.age < 18 ∨ ((m.age = 18 ∨ (m.age < 24 ∧ m.student)) ∧ 2*m.earned911 ≤ m.support))

theorem coverage (m : Minor) : minor m = true ↔ covered m := by
  simp [minor,covered,Family.ageSupport,and_assoc]

theorem income_limit (m : Minor) :
    let item := m.directItemsIfItemizing.getD 0
    let invest := m.agiOtherThanEarned911 - (m.distributionFromDisabilityTrust652or662 : Int)
    netUnearned m ≤ m.taxable ∧
      Rules.Clauses (covered m) (item > 1350) 0
        (min m.taxable (invest-2700).toNat)
        (min m.taxable (invest-1350-item).toNat) (netUnearned m) := by
  simp only [netUnearned,Rules.Clauses, ← coverage]
  split <;> simp_all <;> omega

-- The identity of the person whose TIN must be supplied is determined
-- separately. No TIN need be stored to compute this legal obligation.
theorem return_rows (q : FamilyTax) :
    tax2025 (.child q) = .taxableMinorAndTINRequired (allocation q) (minor q.child) ∧
    inCalifornia (.family q) = .regularDollars (allocation q) := ⟨rfl,rfl⟩

theorem pooled_allocation (p : FamilyTax) :
    let x := netUnearned p.child
    let n := x + (p.qualifyingSiblings.map netUnearned).sum
    let child := p.taxOnChildReducedByNet
    let share := ((p.parentIncludingEntirePool - p.parentAlone)*x + n/2)/n
    Rules.Clauses (x > 0) (child+share < p.childTax)
      p.childTax (child+share) p.childTax (allocation p) ∧ (x > 0 → n > 0) := by
  simp only [Rules.Clauses,allocation,pooled]
  split <;> grind

theorem parent_choice (p : Parent) :
    Rules.Clauses (p.parentsUnmarried = false) p.separate
      (match p.firstCustodial152e with | none => .checkCustodyOrTie
                                       | some first => if first then .first else .second)
      Chosen.joint
      (if p.taxableFirst = p.taxableSecond then .checkCustodyOrTie
       else if p.taxableFirst > p.taxableSecond then .first else .second)
      (whose p) := by
  simp only [Rules.Clauses,whose]; grind

-- For noncoincident years, an independently established regulation
-- can substitute for the parent year ending within the child's year.
def chosenYear (firstDay lastDay parentClose : Nat) (regulatoryChoice : Option Bool) : Bool :=
  regulatoryChoice.getD (firstDay ≤ parentClose && parentClose ≤ lastDay)

theorem calendar_choice (b e t : Nat) (overrideYear : Option Bool) :
    chosenYear b e t overrideYear = true ↔
      overrideYear = some true ∨ (overrideYear = none ∧ b ≤ t ∧ t ≤ e) := by
  cases overrideYear <;> simp [chosenYear]
end TaxLaw.ChildRates
