import TaxLaw.StatutoryParticipationLimits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan

inductive AutomaticPlanScope where
  | deferredCash | annuitySalary | simple | governmental | church
  deriving Repr, ToJson, FromJson, DecidableEq

def automaticArrangementRows (facts : AutomaticPlanScope × WorkerPlan) : List Finding :=
  let (type,staff) := facts
  let p := staff.automaticPlan
  let covered := type == .deferredCash || type == .annuitySalary
  let result := (requirements staff).toOption
  let datesOK := result.isSome && (covered == (p.subject401kOrSalary403b && !p.simpleGovernmentOrChurch))
  let mandate := datesOK && mandated p
  let good := mandate && terms p
  let due := employeeEligible staff.turns21ByEligibility staff.eligibleYears1000 staff.hoursInLastTwo.1 staff.hoursInLastTwo.2
  let rate := automaticRate p staff.completedParticipationYears staff.employeeElects
  let prior := datesOK && earlierPlan p
  let anniversary := ISO.afterMonths p.businessAndPredecessorsSince 36
  let first := p.firstYearEndNormallyOverTen.map (fun d => ISO.afterMonths d 12)
  let requires := instructionIf mandate
  [instructionIf mandate "Automatic contribution rules apply." ++ reviewIf (!datesOK) "Check arrangement type, dated employer and qualified participant facts.",
   instructionIf (mandate && !good && type == .deferredCash) "Ineligible §401(k) arrangement.",
   instructionIf (mandate && !good && type == .annuitySalary) "Annuity fails §403(b).",
   instructionIf good "Eligible §414(w)(3) automatic contribution arrangement.",
   requires "Permit §414(w)(2) withdrawals.",
   ratioIf (good && due && rate.isSome) (rate.getD 0) 100,
   ratioIf mandate p.uniformInitialPercent 100 ++ requires "Start uniformly at 3–10% absent express election.",
   ratioIf good (normalRate p staff.completedParticipationYears) 100 ++ requires "Annual one-point steps to 10–15%, subject to individual override.",
   instructionIf true "Earlier year-end 10% cap outside §401(k)(12) and (13) does not govern 2025 plan years.",
   requires "Follow 29 USC §1104(c)(5) default investment absent direction.",
   instructionIf (!mandate && datesOK) "Employer or arrangement exempt.",
   instructionIf (type == .simple) "SIMPLE §401(k)(11) exception.",
   instructionIf prior "Existing plan at enactment.",
   dateIf (prior && type == .deferredCash) p.planEstablished,
   dateIf (prior && type == .annuitySalary) p.planEstablished,
   optionalDate (p.joinedMultiEmployer.filter (fun d => d.stamp > 20221229)) ++ instructionIf (p.joinedMultiEmployer.any (fun d => d.stamp > 20221229)) "New participant employer tested as separate plan.",
   instructionIf (type == .governmental || type == .church) "Governmental and church plans exempt.",
   dateIf datesOK anniversary ++ instructionIf (datesOK && anniversary.stamp > p.planYearStart.stamp) "Business and predecessors younger than three years.",
   optionalDate first ++ instructionIf (first.all (fun d => d.stamp > p.planYearStart.stamp)) "Within small employer exemption.",
   instructionIf p.joinedMultiEmployer.isSome "Apply age and size exceptions to each employer."]

def lateAdopter401Plan (declines : Bool) : AutomaticPlanScope × WorkerPlan :=
  (.deferredCash,newAdopter 500 0 declines)

theorem joining_changes_enrollment :
    automaticRate (lateAdopter401Plan false).2.automaticPlan 9 none = some 12 ∧
    automaticRate (lateAdopter401Plan true).2.automaticPlan 9 (some 0) = some 0 ∧
    automaticRate previousPlan.automaticPlan 9 none = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
