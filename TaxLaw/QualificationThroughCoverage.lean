import TaxLaw.MeasuringYearsOfEmployment

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan California

inductive ExcludedBenefitPlan where
  | none | publicBody | church (irrevocablyElected : Bool)
  | withoutEmployerMoneySince1974 | fraternalOrVebaEmployeeFunded
  deriving Repr, ToJson, FromJson, DecidableEq

def ordinaryParticipationTest (kind : ExcludedBenefitPlan) :=
  kind == .none || kind == .church true

/-- Keep paragraph positions even when the statute excepts an entire plan. -/
def whenPlanApplies (applies : Bool) (rows : List Finding) :=
  rows.map (fun r => r.map (fun n => if applies then n else CodeConstructionLaw.clause True True n.effect))

structure EligibilityInPlan where
  service : PlanServiceWindow
  exemptSchoolImmediate : Bool
  twoYearImmediate : Bool
  minimumAge : Nat
  minimumYears : Nat
  excludesByUpperAge : Bool
  satisfiedAsOf : Date
  nextPlanYear : Date
  entry : Date
  separatedBeforeDeadline : Bool
  ageOnSatisfaction : Nat
  otherEntryRequirementsMet : Bool
  deriving Repr, ToJson, FromJson

def requiredServiceBy (x : EligibilityInPlan) :=
  mandatoryYearsAfterReentry x.twoYearImmediate x.service

def reasonableWaiting (x : EligibilityInPlan) :=
  !x.excludesByUpperAge && x.minimumAge ≤ (if !x.twoYearImmediate && x.exemptSchoolImmediate then 26 else 21) &&
    x.minimumYears ≤ (if x.twoYearImmediate then 2 else 1)

def protectedEntryDay (x : EligibilityInPlan) : Option Date := do
  guard (reasonableWaiting x && x.ageOnSatisfaction ≥ x.minimumAge && requiredServiceBy x ≥ x.minimumYears &&
    x.otherEntryRequirementsMet && !x.separatedBeforeDeadline && x.satisfiedAsOf.valid &&
    x.nextPlanYear.valid && x.satisfiedAsOf.stamp < x.nextPlanYear.stamp)
  return entryBy x.satisfiedAsOf x.nextPlanYear

structure CoverageSelection where
  exclusion : ExcludedBenefitPlan
  meetsPriorParticipationRules : Bool
  facts : Coverage
  excludedEmployeesAndPercentagesVerified : Bool
  selectedAveragePeriodYears : Nat
  averageUsesLowestWaitingRequirements : Bool
  separateLinesElect : Bool
  separateLinesCleared : Bool
  trustsCombined : Nat
  annuitiesCombined : Nat
  changeOn : Option Date
  endFirstPlanYearAfterChange : Option Date
  qualifyingAcquisitionOrGroupChange : Bool
  priorTestPassed : Bool
  unchangedExceptTransaction : Bool
  onlyPlanCreditESOP : Bool
  highestESOPAllocationBP : Nat
  taxCreditEligibleEmployees : Nat
  taxCreditBenefitingEmployees : Nat
  assessmentDay : Date
  deriving Repr, ToJson, FromJson

def acquisitionGrace (x : CoverageSelection) :=
  x.qualifyingAcquisitionOrGroupChange && x.priorTestPassed && x.unchangedExceptTransaction &&
    x.changeOn.any (fun d => d.valid && d.stamp ≤ x.assessmentDay.stamp) &&
    x.endFirstPlanYearAfterChange.any (fun d => d.valid && x.assessmentDay.stamp ≤ d.stamp)

def soleESOPProtection (q : CoverageSelection) :=
  q.onlyPlanCreditESOP && q.facts.nondiscriminatoryClass &&
    q.taxCreditBenefitingEmployees ≤ q.taxCreditEligibleEmployees &&
    2*q.taxCreditBenefitingEmployees ≥ q.taxCreditEligibleEmployees && q.highestESOPAllocationBP ≤ 200

def selectedMinimumCoverage (q : CoverageSelection) : Option Bool :=
  let c := q.facts
  if !ordinaryParticipationTest q.exclusion then some (q.exclusion == .publicBody || q.meetsPriorParticipationRules)
  else if !q.excludedEmployeesAndPercentagesVerified || !q.assessmentDay.valid2025 ||
    c.highBenefiting > c.highCompensated || c.othersBenefiting > c.otherEmployees ||
    q.selectedAveragePeriodYears == 0 || q.selectedAveragePeriodYears > 3 ||
    (q.separateLinesElect && !(q.separateLinesCleared && c.nondiscriminatoryClass)) then none
  else some (acquisitionGrace q || soleESOPProtection q || broadCoverage c)

def waitingAndBreakRows (x : EligibilityInPlan) : List Finding :=
  let day := protectedEntryDay x
  let p := x.service
  let complete := fullServiceYear p
  [instructionIf (!reasonableWaiting x) "Age or service requirement defeats trust qualification.",
   countIf true (if x.exemptSchoolImmediate && !x.twoYearImmediate then 26 else 21),
   countIf true (if x.twoYearImmediate then 2 else 1),
   instructionIf x.twoYearImmediate "Full immediate nonforfeitability after at most two years.",
   instructionIf (x.exemptSchoolImmediate && !x.twoYearImmediate) "Exclusively exempt educational employees with full vesting after one year.",
   instructionIf x.excludesByUpperAge "Prohibit maximum participation age.",
   countIf complete 1 ++ instructionIf true "Measure 1,000 hours over twelve months from hire. Permitted plan-year measurement after an insufficient initial period.",
   instructionIf p.seasonalEquivalenceMet "Apply shorter customary seasonal industry rule.",
   countIf true p.employmentHours,
   countIf (p.maritimeDays ≥ 125) 1000,
   optionalDate day ++ instructionIf (day.any (fun last => x.entry.valid && x.entry.stamp > last.stamp)) "Untimely entry fails minimum participation.",
   dateIf day.isSome x.nextPlanYear,
   dateIf day.isSome (ISO.afterMonths x.satisfiedAsOf 6),
   instructionIf x.separatedBeforeDeadline "Earlier separation exception.",
   countIf true (requiredServiceBy x),
   instructionIf (p.priorConsecutiveBreaks > 0 && x.twoYearImmediate && p.retainedPrebreakYears < 2) "May drop pre-break service before completing two-year threshold.",
   instructionIf (p.priorConsecutiveBreaks > 0 && yearsAfter p == 0) "May defer restoration until one post-break service year."] ++ serviceCreditAndAbsence p
end TaxLaw.CorporateEarningsLaw
