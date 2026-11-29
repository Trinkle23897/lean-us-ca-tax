import TaxLaw.ClaimedCredits
namespace TaxLaw.ParentLaw
open Lean
def familyCodes : List Code :=
  [.individualTax,.childTax,.workerTax,.federalGross,.federalNet,.federalTaxable,
   .accident,.discount,.exemptions,.family,.medicine,.stateOrder,.earnedCA,
   .youthCA,.childCare,.perUnit,.phased,.joint,.stateFamily,.stateGross,
   .stateNet,.stateTaxable,.stateStandard,.stateExcluded]
def statusCodes := [Assess.Code.titleTest,.marriedTest,.adoptHead,.adoptMarried,.usTable,.incomeTax,.stateTable]
def earlierCodes := [Code.beforeCare,.beforeBenefit,.beforeStudy,.precedingOrder,.earlierEarned,.precedingYouth,.earlierCare]
def changedCodes := [Code.afterCare,.afterBenefit,.afterStudy]
-- Equality of just the implemented 2025 computations, under BOTH
-- section texts. No assertion that other legal effects coincide.
def Overlap (left right : Code) :=
    ∀ q v, Gives left q v ↔ Gives right q v
def StateVersions :=
    Overlap .earnedCA .earlierEarned ∧ Overlap .youthCA .precedingYouth ∧
    Overlap .childCare .earlierCare ∧ Overlap .stateOrder .precedingOrder
theorem unchanged_2025_terms : StateVersions := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro q v <;> rw [entered,entered] <;> cases q <;> rfl
def appliesByYear (a : Bool) (x : TaxPeriod) (s : AcademicYear) :=
    (∀ p, Gives (if a then .afterCare else .beforeCare) (.rate x) (.rate p) ↔
          years a x ∧ p = creditRate a x) ∧
    (∀ p, Gives (if a then .afterBenefit else .beforeBenefit) (.limitYear x) (.limitYear p) ↔
          years a x ∧ (if x.filing = .mfs then 2*p else p) = (if a then 7500 else 5000)) ∧
    (∀ b, Gives (if a then .afterStudy else .beforeStudy) (.schoolID s) (.schoolID b) ↔
         years a ⟨s.start,.single,0⟩ ∧ (b = true ↔ educationNumbers a s))
theorem three_effective_dates (a : Bool) (x : TaxPeriod) (s : AcademicYear) : appliesByYear a x s := by
  refine ⟨?_,?_,?_⟩ <;> intro v <;> rw [entered]
  · rw [← date_and_rate]
    cases a <;> change (rate _ x).map Reply.rate = _ ↔ _ <;> simp
  · rw [← each_period_limit]
    cases a <;> change (ceiling129 _ x).map Reply.limitYear = _ ↔ _ <;> simp
  · rw [← academic_identification]
    cases a <;> change (schoolId _ s).map Reply.schoolID = _ ↔ _ <;> simp
end TaxLaw.ParentLaw
