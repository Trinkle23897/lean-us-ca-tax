import TaxLaw.MaternityBenefits
namespace TaxLaw.HealthPlans
open SourceReading Procedure Merchants Lean
inductive Event where
  | cobraExhausted | otherEligibilityLost | contributionStopped | medicaidOrChipLossOrAssistance
  | marriage | birth | adoptionOrPlacement
  deriving Repr,DecidableEq,ToJson,FromJson
structure Request where
  reason : Event
  eligibleForRequest : Bool
  otherCoverageAtOffer : Bool
  statementProperlyRequiredWithNotice : Bool
  providedStatement : Bool
  eventDate : Date
  dependentCoverageAvailableFrom : Date
  requestedOn : Date
  deriving Repr,ToJson,FromJson
def joining (e : Event) := e==.birth || e==.marriage || e==.adoptionOrPlacement
def protectedThrough (r : Request) : Date :=
 if joining r.reason then
   let first := if r.eventDate.stamp≥r.dependentCoverageAvailableFrom.stamp
                   then r.eventDate else r.dependentCoverageAvailableFrom
   Examination.add 29 first
 else Examination.add (if r.reason==.medicaidOrChipLossOrAssistance then 60 else 30) r.eventDate
def mustAccept (r : Request) := r.eligibleForRequest &&
 (joining r.reason || r.reason==.medicaidOrChipLossOrAssistance ||
     (r.otherCoverageAtOffer && (!r.statementProperlyRequiredWithNotice || r.providedStatement))) &&
 (!joining r.reason || r.dependentCoverageAvailableFrom.stamp≤r.requestedOn.stamp) &&
  r.eventDate.stamp≤r.requestedOn.stamp && r.requestedOn.stamp≤(protectedThrough r).stamp
def latest (r : Request) :=
 if !joining r.reason || !mustAccept r then none
 else if r.reason==.marriage then some (months {r.requestedOn with day:=1} 1)
 else some r.eventDate
theorem immediate_birth (r : Request) (b : r.reason=.birth) (a : mustAccept r) :
 latest r=some r.eventDate := by simp [latest,joining,b,a]
structure Denial where
  multiemployerOrWelfareArrangement : Bool
  unpaid : Bool
  intentionalFraud : Bool
  materialNoncompliance : Bool
  exitingRegion : Bool
  networkNoEnrolleesLivingResidingOrWorkingInArea : Bool
  ruleAppliedUniformly : Bool
  failureOfAgreementOrCoveredEmployment : Bool
def exception9803 (d : Denial) :=
 d.unpaid || d.intentionalFraud || d.materialNoncompliance || d.exitingRegion ||
   (d.networkNoEnrolleesLivingResidingOrWorkingInArea && d.ruleAppliedUniformly) ||
     d.failureOfAgreementOrCoveredEmployment
structure Parity where
  providesBoth : Bool
  statutorySmallOrYearExemptionOperativeAfterOtherLaws : Bool
  withinPredominantFinancialAndTreatmentLimits : Bool
  separateMentalCostOrTreatmentLimits : Bool
  actuarialCertifiedAfterComplyingSixMonths : Bool
  firstAppliedYear : Bool
  attributableCostIncrease : Nat
  actualPlanCost : Nat
def nextYearExemptionTest (q : Parity) :=
 q.actuarialCertifiedAfterComplyingSixMonths &&
 q.actualPlanCost*(if q.firstAppliedYear then 2 else 1)<100*q.attributableCostIncrease
def earlierOf (a b : Date) := if a.stamp≤b.stamp then a else b
def specialEnrollment : Article "US:9801" :=
  ⟨onFacts (fun r : Request => (protectedThrough r,mustAccept r,latest r))⟩
def discrimination : Article "US:9802" :=
  ⟨direct (fun q : Bool × Bool × Bool × Bool => q.1)
    (fun (_basedOnListedFactor,eligibilityDiscrimination,higherIndividualThanPeer,permittedProgram) =>
       eligibilityDiscrimination || (higherIndividualThanPeer && !permittedProgram))⟩
def renewCoverage : Article "US:9803" :=
  ⟨direct Denial.multiemployerOrWelfareArrangement (fun d => !exception9803 d)⟩
def mentalBenefits : Article "US:9812" :=
  ⟨direct (fun q : Parity => q.providesBoth && !q.statutorySmallOrYearExemptionOperativeAfterOtherLaws)
    (fun q => (q.withinPredominantFinancialAndTreatmentLimits && !q.separateMentalCostOrTreatmentLimits,
                 nextYearExemptionTest q))⟩
def studentLeave : Article "US:9813" :=
  ⟨direct (fun q : Bool × Bool × Bool × Date × Date => q.1 && q.2.1 && q.2.2.1)
  (fun (_coveredDependentByStudentStatus,_qualifiedLossDueToNecessaryLeave,_doctorCertified,
    firstDay,otherwiseEnds) => ("Protect same benefits until",earlierOf (months firstDay 12) otherwiseEnds))⟩
end TaxLaw.HealthPlans
