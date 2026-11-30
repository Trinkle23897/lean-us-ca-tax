import TaxLaw.DisasterDeclarationPeriods
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (DisasterAreaStatus)

def federalEmergency (q : FederalEvent) : Plan DeadlineEffect :=
  let grant := discretionaryDates q
  let allow := authorizedEvent q
  let applicable := q.secretaryFoundAffectedTaxpayer && allow
  let covered := applicable && grant.isSome
  let granted := grant.getD (q.declared,q.declared)
  let required := (protectedPeriod q).isSome
  let range := (protectedPeriod q).getD (q.earliestIncident,q.declared)
  let area := q.majorDisasterAndStafford408
  let plan := allow && q.affectedEmployeePlanOrRelatedPerson
  let holder := fun (k : DisasterAreaStatus) => deadlineRule (area && q.person == k) false
    "Qualified taxpayer in the covered disaster area."
  let planAction := fun (a : BenefitAction) =>
    deadlineRule (required && eligiblePlanStep q && q.planAction==a) false "Apply the mandatory period to the plan action."
  ⟨"US:7508A", [
    [deadlineRule applicable false "Secretary may specify a period of up to one year.",
     clause covered False (.range "Secretary-specified period" granted.1 granted.2)],
    [deadlineRule (covered && timeActs.contains q.act) false
       "Determine timeliness without other subtitle extensions for periods after the determined event date."],
    [deadlineRule covered (q.act == .overpaymentInterestAmount) "Disregard specified period for interest, penalties and additions after the event."],
    [deadlineRule covered false "Disregard period in determining amount of credit or refund."],
    [deadlineRule plan false "May disregard up to one year for a pension or employee plan act. Relief alone creates no plan terms violation.",
     clause (plan ∧ grant.isSome) False (.range "Employee-benefit plan" granted.1 granted.2)],
    [deadlineRule (canAcceptStateRequest q.declared q.state) false "May apply (a) and (b) to qualified state declaration."],
    [deadlineRule (qualifiedStateEvent q.state) false
       "State event of required magnitude. Fire, flood or explosion qualifies regardless of cause."],
    [deadlineRule true false "State includes DC, Puerto Rico, Virgin Islands, Guam, American Samoa and Northern Mariana Islands."],
    [deadlineRule true false "Apply §7508(b) to overpayment interest.",
     deadlineRule (filingRelief q && q.timelyReturnAfterRelief) false "Disapply §6611(b)(3) and (e)."],
    [clause required False (.range "Mandatory period" range.1 range.2)],
    [issueDate required "First incident day in declaration" (some range.1)],
    [issueDate required "Last day based on later of declaration and earliest incident" (some range.2),
     clause required False (.extraDays (Returns.extraDays q.declared))],
    [deadlineRule (required && disasterAct q.act && Returns.personCovered q.person) false
       "Disregard period for §7508(a)(1)(A) through (F). Ignore other extensions for periods after its end."],
    [deadlineRule (area && Returns.personCovered q.person) false "Individual or taxpayer falls within the affected classes."],
    [holder .home],[holder .principalNonEmployeeBusiness],[holder .reliefWorker],[holder .records],
    [holder .killedOrInjuredVisitor],[holder (.eligibleSpouse true)],
    [deadlineRule area false "Major disaster with presidential Stafford §408 financial assistance."],
    [deadlineRule (required && eligiblePlanStep q) false "Apply similar period to enumerated plan transactions."],
    [planAction .qualifyingContribution219or404],[planAction .distribution408d4],
    [planAction .recharacterization408Ad6],[planAction .rollover402or403or408],
    [deadlineRule (required && grant.isSome) false "Add any nonoverlapping period. Coincident periods run concurrently."],
    [deadlineRule (q.sameAreaDeclarations.any (sameWindow q)) false "Determine a separate period for each declaration."],
    [deadlineRule q.fireWithStafford420 false "Fire assisted under Stafford §420 is significant."],
    [deadlineRule (refundLookback q) false "Treat disregarded return-filing time as an extension for §6511(b)(2)(A)."]]⟩

theorem enactment_dates_differ (s : StateRequest) :
  canAcceptStateRequest ⟨2025,7,24⟩ s=false ∧
  (canAcceptStateRequest ⟨2025,7,25⟩ s ↔
    qualifiedStateEvent s ∧ s.governorOrDCMayorRequestedInWriting ∧ s.consultedFEMAAdministrator) := by
  simp [canAcceptStateRequest,Date.stamp,and_assoc]
end TaxLaw.CodeConstructionLaw
