import TaxLaw.QualificationThroughCoverage

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan

def minimumCoverageRows (x : CoverageSelection) : List Finding :=
  let c := x.facts
  let bypass := !ordinaryParticipationTest x.exclusion
  let result := selectedMinimumCoverage x
  let active := !bypass && result.isSome
  let high := c.highCompensated
  let low := c.otherEmployees
  let ratio := active && high > 0 && 10*c.othersBenefiting*high ≥ 7*c.highBenefiting*low
  let average := active && c.nondiscriminatoryClass && 10*c.averageBenefitOthersBP ≥ 7*c.averageBenefitHighBP
  let purchase := active && x.qualifyingAcquisitionOrGroupChange
  let union := active && x.trustsCombined+x.annuitiesCombined ≥ 2
  let qualifies := instructionIf active
  let election := x.exclusion == .church true
  let yes := fun (e : ExcludedBenefitPlan) => instructionIf (x.exclusion == e) "Ordinary participation rules excepted."
  [instructionIf (result == some false) "Minimum coverage required for qualification fails." ++ reviewIf result.isNone "Verify plan designation, counts, periods, exclusions and separate line approvals.",
   ratioIf (active && 10*c.othersBenefiting ≥ 7*low) c.othersBenefiting low,
   instructionIf ratio "Relative percentage test satisfied.",
   ratioIf active c.othersBenefiting low,
   ratioIf active c.highBenefiting high,
   instructionIf average "Average-benefit alternative available.",
   instructionIf average "Both classification and percentage tests satisfied.",
   instructionIf (active && c.nondiscriminatoryClass) "Secretary accepts nondiscriminatory classification.",
   ratioIf active c.averageBenefitOthersBP c.averageBenefitHighBP,
   qualifies "Average employee benefit percentages including those receiving none.",
   qualifies "Compute employee ratio.",
   qualifies "Aggregate employer-provided benefits or contributions over all qualified plans relative to compensation.",
   countIf active x.selectedAveragePeriodYears,
   countIf (active && x.selectedAveragePeriodYears == 1) 1,
   countIf (active && x.selectedAveragePeriodYears > 1) x.selectedAveragePeriodYears,
   qualifies "Obtain consent to revoke or modify measurement election.",
   qualifies "Special population for average percentages.",
   instructionIf (active && !x.averageUsesLowestWaitingRequirements) "Do not apply general waiting exclusion.",
   instructionIf (active && x.averageUsesLowestWaitingRequirements) "Elect lowest age and service requirements under any qualified plan.",
   qualifies "Include qualifying §401(a) and §403(a) plans evaluated without subsection (b).",
   qualifies "Net out excluded employees.",
   qualifies "Exclude collective units where retirement benefits were bargained in good faith.",
   qualifies "In covered pilot trust exclude outsiders.",
   qualifies "Exclude nonresident aliens without United States earned income from employer.",
   qualifies "Restore agreement-covered plan workers and treat management pilots as covered.",
   qualifies "Waiting-period exclusion requires both conditions.",
   qualifies "Plan specifies minimum age and service.",
   qualifies "All below minima excluded from participation.",
   qualifies "Exclude those below minima in population.",
   qualifies "May exclude employees under ordinary minima if separately covered and tested.",
   qualifies "Use first entry date for similarly aged and tenured worker.",
   instructionIf (active && x.separateLinesElect) "§414(r) line-by-line election.",
   instructionIf (x.separateLinesElect && !c.nondiscriminatoryClass) "Separate testing unavailable without permissible classification.",
   qualifies "Apply supplementary rules.",
   countIf active high,
   instructionIf union "Employer designates aggregated plan.",
   countIf (union && x.annuitiesCombined == 0) x.trustsCombined,
   countIf (union && x.trustsCombined > 0 && x.annuitiesCombined > 0) (x.trustsCombined+x.annuitiesCombined),
   countIf (union && x.trustsCombined == 0) x.annuitiesCombined,
   instructionIf union "Aggregate also for §401(a)(4).",
   instructionIf (purchase && acquisitionGrace x) "Deemed coverage during qualifying group change.",
   instructionIf (purchase && x.priorTestPassed) "Coverage met immediately before each change.",
   instructionIf (purchase && x.unchangedExceptTransaction) "No other significant change.",
   instructionIf purchase "Transition period.",
   optionalDate (x.changeOn.filter (fun _ => purchase)),
   optionalDate (x.endFirstPlanYearAfterChange.filter (fun _ => purchase)),
   instructionIf (active && soleESOPProtection x) "Sole tax-credit ESOP protected.",
   ratioIf x.onlyPlanCreditESOP x.taxCreditBenefitingEmployees x.taxCreditEligibleEmployees,
   ratioIf x.onlyPlanCreditESOP x.highestESOPAllocationBP 10000,
   qualifies "Count eligible §401(k) or (m) employees as benefiting.",
   instructionIf (active && low == 0) "Only highly compensated employees. Coverage deemed met.",
   qualifies "Apply implementing safeguards including consistent employee and plan populations.",
   instructionIf bypass "Apply subsection (c)(2) instead.",
   yes .publicBody,
   yes (.church false),
   yes .withoutEmployerMoneySince1974,
   yes .fraternalOrVebaEmployeeFunded,
   instructionIf (bypass && result == some true) "Pass as governmental or with former §401(a)(3) participation requirements.",
   instructionIf election "Apply participation, vesting and funding provisions to electing church plan.",
   instructionIf election "Binding irrevocable election."]

def participationStandards (p : EligibilityInPlan × CoverageSelection) :=
  whenPlanApplies (ordinaryParticipationTest p.2.exclusion) (waitingAndBreakRows p.1) ++ minimumCoverageRows p.2

def testingPensionCoverage (benefited : Nat) : EligibilityInPlan × CoverageSelection :=
  let plan : EligibilityInPlan := ⟨protectedParent 1200,false,false,21,1,false,
    ⟨2025,2,18⟩,⟨2026,1,1⟩,⟨2025,8,18⟩,false,26,true⟩
  let coverage : CoverageSelection :=
    ⟨.none,false,⟨10,5,100,benefited,false,650,300⟩,true,1,false,false,false,2,0,none,none,
      false,false,false,false,0,0,0,⟨2025,12,31⟩⟩
  (plan,coverage)

theorem relative_coverage_and_entry :
    selectedMinimumCoverage (testingPensionCoverage 35).2 = some true ∧
    selectedMinimumCoverage (testingPensionCoverage 34).2 = some false ∧
    protectedEntryDay (testingPensionCoverage 35).1 = some ⟨2025,8,18⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
