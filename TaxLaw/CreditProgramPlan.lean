import TaxLaw.AnnualAgencyFunds
namespace TaxLaw.FinancingLaw
open Lean
structure Round where
 qualifiedPlanFollowing42m1BC : Bool
 annualApplicationPeriods : Nat
 lawRuleOrSimilarEventPreventsTwo : Bool
 deadlinesPeriodCapsAndAllocationDatesSet : Bool
 prefersEarlySubmissions : Bool
 year : Nat
 daysAfterAlignmentWhenFirstApplication : Nat
 updatedBondSurveyCompletedBeforeCDLACApplications : Bool
 allCostsUnitsDensityProximityLocationAffordabilityAndUpdatedDefinitionsConsidered : Bool
 consideredMaximumNeedsAndFiveAmenityPointsForFarmworkers : Bool
 consideredFarmworkerHousingTypeAndRuralAmenityPoints : Bool
 deriving Repr,ToJson,FromJson
def roundRules (earlier : Bool) (x : Round) :=
 (x.qualifiedPlanFollowing42m1BC && (x.annualApplicationPeriods≥2 || x.lawRuleOrSimilarEventPreventsTwo) &&
   x.deadlinesPeriodCapsAndAllocationDatesSet && !x.prefersEarlySubmissions,
  (x.year != 2021 || (x.daysAfterAlignmentWhenFirstApplication≥30 &&
       x.updatedBondSurveyCompletedBeforeCDLACApplications)) &&
  (x.year<2021 || x.allCostsUnitsDensityProximityLocationAffordabilityAndUpdatedDefinitionsConsidered) &&
   x.consideredMaximumNeedsAndFiveAmenityPointsForFarmworkers &&
    (earlier || x.consideredFarmworkerHousingTypeAndRuralAmenityPoints),
  x.year==2021)
theorem deadlines_scoring_emergency (earlier : Bool) (x : Round) (v : Bool × Bool × Bool) :
 some (roundRules earlier x)=some v ↔
 (v.1 ↔ x.qualifiedPlanFollowing42m1BC ∧ x.deadlinesPeriodCapsAndAllocationDatesSet ∧
   ¬x.prefersEarlySubmissions ∧ (x.annualApplicationPeriods<2 → x.lawRuleOrSimilarEventPreventsTwo)) ∧
 (v.2.1 ↔ (x.year=2021 → 30≤x.daysAfterAlignmentWhenFirstApplication ∧ x.updatedBondSurveyCompletedBeforeCDLACApplications) ∧
  (x.year≥2021 → x.allCostsUnitsDensityProximityLocationAffordabilityAndUpdatedDefinitionsConsidered) ∧
  x.consideredMaximumNeedsAndFiveAmenityPointsForFarmworkers ∧ (¬earlier → x.consideredFarmworkerHousingTypeAndRuralAmenityPoints)) ∧
 (v.2.2 ↔ x.year=2021) := by
 rcases v with ⟨a,b,c⟩
 simp [roundRules,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer c];grind
-- Only classes expressly included in the supplemental program;
-- no inference of exclusion from the word "include".
structure Supplement where
 year : Nat
 qualifyingSubsidizedNewWithoutRehab42e : Bool
 qualifyingNonresidentialRepurposingWithinFiveYears : Bool
 alreadyReceivingUnsubsidizedAllocation : Bool
 minimum42and142andBothCommittees : Bool
 canCommenceWithinDays : Nat
 dedicatedToMixedIncomeProgram : Bool
 cdlacCompetition : Bool
 amountUnallocatedAfterLastCDLACRound : Bool
 unsubsidized42Eligible : Bool
 deriving Repr,ToJson,FromJson
def specialFunding (x : Supplement) :=
 let classes:=x.qualifyingSubsidizedNewWithoutRehab42e || x.qualifyingNonresidentialRepurposingWithinFiveYears
 let exception:=x.unsubsidized42Eligible && (x.amountUnallocatedAfterLastCDLACRound ||
   (x.cdlacCompetition && !x.dedicatedToMixedIncomeProgram))
 let year:=x.year≥2020 && (x.year != 2020 || (x.minimum42and142andBothCommittees && x.canCommenceWithinDays≤180))
 (year && !x.alreadyReceivingUnsubsidizedAllocation && (classes || exception),
   !x.cdlacCompetition && !x.amountUnallocatedAfterLastCDLACRound)
theorem funds_and_construction (x : Supplement) (v : Bool × Bool) :
 some (specialFunding x)=some v ↔
 (v.1 ↔ x.year≥2020 ∧ (x.year=2020 → x.minimum42and142andBothCommittees ∧ x.canCommenceWithinDays≤180) ∧
 ¬x.alreadyReceivingUnsubsidizedAllocation ∧
 (x.qualifyingSubsidizedNewWithoutRehab42e ∨ x.qualifyingNonresidentialRepurposingWithinFiveYears ∨
 (x.unsubsidized42Eligible ∧ (x.amountUnallocatedAfterLastCDLACRound ∨ (x.cdlacCompetition ∧ ¬x.dedicatedToMixedIncomeProgram))))) ∧
 (v.2 ↔ ¬x.cdlacCompetition ∧ ¬x.amountUnallocatedAfterLastCDLACRound) := by
 rcases v with ⟨a,b⟩
 simp [specialFunding,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b];grind
-- State coordination of a named paragraph/subparagraph of
-- §42(h). When asking about (6)(E), isolate (i)(II).
inductive ExceptionH where
 | waived | chargeWholeFourYears | noChangeHere
 deriving DecidableEq,Repr,ToJson
def apply42hCA (ref : Nat × String) : ExceptionH :=
 if ref.1=2 then .chargeWholeFourYears
 else if [3,4,5,7,8].contains ref.1 || (ref.1==6 && ["E(i)(II)","F","G","I"].contains ref.2) then .waived
 else .noChangeHere
theorem aggregate_modifications (x : Nat × String) (v : ExceptionH) :
 some (apply42hCA x)=some v ↔
 (v=.chargeWholeFourYears ↔ x.1=2) ∧
 (v=.waived ↔ x.1∈[3,4,5,7,8] ∨ (x.1=6 ∧ x.2∈["E(i)(II)","F","G","I"])) := by
 cases v <;>simp [apply42hCA] <;>grind (splits:=17)
end TaxLaw.FinancingLaw
