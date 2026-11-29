import TaxLaw.Deductible
namespace TaxLaw.DeductionRules
open Lean
open TaxCode.Individual Definitions

/-! Amounts other than the standard deduction have passed the
    respective substantive and temporal tests. -/
theorem amount_classes (k : Deduction) (n : Nat) :
    usDefinition (.isItemized k) = .yes (decide (k = .itemized)) ∧
    belowAmount k n = if k = .personal151 ∨ k = .qualifiedBusiness199A ∨
      k = .tips224 ∨ k = .overtime225 ∨ k = .interest163h4A ∨ k = .disaster165h6B then n else 0 := by
  cases k <;> simp [usDefinition,belowAmount]

theorem method63 (d : Deductions) :
    let afterSpecial := d.gross - d.above - (d.remainingAllowed.map fun x => belowAmount x.1 x.2).sum
    Rules.Clauses d.individual d.itemizesByValidElection (afterSpecial - d.itemsAfterLimits)
      (afterSpecial - usStandard d.facts) (afterSpecial - d.itemsAfterLimits) (taxable d) := by
  simp only [Rules.Clauses, taxable]
  grind

theorem method17073 (d : Deductions) :
    let agi := d.gross - d.above
    Rules.Clauses d.individual d.itemizesByValidElection (agi - d.itemsAfterLimits)
      (agi - caStandard d.facts) (agi - d.itemsAfterLimits) (caTaxable d) := by
  simp only [Rules.Clauses, caTaxable]
  grind

theorem utility_outside_floor (year n : Nat) :
    miscellaneous true year .caUtility17208 n = false := rfl

theorem may_change (c : Change) :
    availableElection c = true ↔
    (c.postFilingChange = false ∧ c.electionOnReturnAsPrescribed) ∨
    (c.postFilingChange ∧ c.complianceWithRegulations ∧ c.correspondingSpouseTaxCompromised7122 = false ∧
      (c.spouseSeparateCorrespondingYear = false ∨
        c.consistentSpouseChange ∧ c.bothConsentedInWritingToAttributableAssessmentDespiteLimitations)) := by
  unfold availableElection; grind

theorem married_status (m : Status) :
    (marriedA m = true ↔ m.marriedAtYearEndOrSpouseDeath ∧ m.divorceOrSeparateMaintenanceDecree = false) ∧
    (apartB m = true ↔ marriedA m ∧ m.filesSeparate ∧
      m.homeIsMainHomeOfChild152fForMoreThanHalfYear ∧ m.entitled151Disregarding152e ∧
      2*m.ownCost > m.householdCost ∧ m.spouseAbsentAllLastSixMonths) := by
  simp [marriedA,apartB,and_assoc]

theorem separate_elections (p : DeductionFacts) (us : B.Facts) (state : Bool) :
    caStandard {p with federal := us} = caStandard p ∧
    usStandard {p with eitherItemizesCalifornia := state} = usStandard p := ⟨rfl,rfl⟩

theorem zero_reason (p : DeductionFacts) (e : Bool) :
    barred p e = true ↔ p.nonresidentAlien ∨ p.shortAccountingChange443a1 ∨
      p.estateTrustCommonTrustFundOrPartnership ∨ p.household.filing = .mfs ∧ e := by
  simp [barred,or_assoc]

theorem federal_components (p : DeductionFacts) :
    let h := p.household
    let std := B.basicStandard h.filing
    let extras := B.additionalCount h p.federal * B.additionalUnit h.filing
    let cap := max 1350 (h.wages + h.seIncome - A.halfSeTax h + p.otherEarned + 450)
    Rules.Clauses (barred p (p.federal.spouseItemizes || p.federal.electItemize == some true) = false)
      (h.canBeClaimedAsDependent ∨ p.spouseDependent) 0 (std + extras)
      (min std cap + extras) (usStandard p) := by
  simp only [Rules.Clauses, usStandard, Standard.standard, Standard.basic,
    B.additionalStandard, Standard.dependentAmount, barred]
  grind

theorem state_components (p : DeductionFacts) :
    let h := p.household
    let std : Int := if h.filing = .single ∨ h.filing = .mfs then 5706 else 11412
    let cap := max 1350 (h.wages + h.seIncome - A.halfSeTax h + p.otherEarned + 450)
    Rules.Clauses (barred p p.eitherItemizesCalifornia = false)
      (h.canBeClaimedAsDependent ∨ p.spouseDependent) 0 std (min std cap) (caStandard p) := by
  simp only [Rules.Clauses, caStandard, California.standard, California.narrow]
  grind
end TaxLaw.DeductionRules
