import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

structure AdvocateCase where
  account : Account
  complaintProblemOrUnsatisfactoryTreatmentByEmployee : Bool
  agencyActionHasCausedIrreparableLoss : Bool
  agencyActionWillCauseIrreparableLoss : Bool
  elapsedDaysOfStayInApplicableLimitationsPeriod : Nat
  originalLimitDay : Int
  deriving Repr, ToJson, FromJson

inductive ReportsTo where
  | executiveOfficer | directorOfDepartment
  deriving Repr, DecidableEq, ToJson

structure AdvocateDuties where
  establishTaxpayersRightsAdvocateReportingDirectlyTo : ReportsTo
  advocateOrDesigneeToFacilitateResolution : Bool
  advocateOrDesigneeToStayAction : Bool
  limitDayAdjustedForStayToDate : Int
  stayChangesAccrualOfPenaltiesOrInterest : Bool
  deriving Repr, DecidableEq, ToJson

def advocateRun (p : Account) (x : AdvocateCase) : Outcome AdvocateDuties :=
  ordinaryWhen (x.account == p)
    ⟨if p == .alcohol || p == .income then .executiveOfficer else .directorOfDepartment,
      x.complaintProblemOrUnsatisfactoryTreatmentByEmployee,
      x.agencyActionHasCausedIrreparableLoss || x.agencyActionWillCauseIrreparableLoss,
      x.originalLimitDay + x.elapsedDaysOfStayInApplicableLimitationsPeriod,false⟩

def advocateLaw (p : Account) (x : AdvocateCase) : Outcome AdvocateDuties → Prop :=
  effectLaw (x.account = p) fun d =>
    (d.establishTaxpayersRightsAdvocateReportingDirectlyTo =
       if p ∈ [Account.income,.alcohol] then .executiveOfficer else .directorOfDepartment) ∧
    (d.advocateOrDesigneeToFacilitateResolution = x.complaintProblemOrUnsatisfactoryTreatmentByEmployee) ∧
    (d.advocateOrDesigneeToStayAction ↔ x.agencyActionWillCauseIrreparableLoss ∨ x.agencyActionHasCausedIrreparableLoss) ∧
    d.limitDayAdjustedForStayToDate - x.originalLimitDay = x.elapsedDaysOfStayInApplicableLimitationsPeriod ∧
    ¬d.stayChangesAccrualOfPenaltiesOrInterest

theorem advocate_agrees (p : Account) (x : AdvocateCase) (y : Outcome AdvocateDuties) :
    advocateRun p x = y ↔ advocateLaw p x y := by
  apply effect_agrees
  · simp
  · rintro ⟨a,b,c,d,e⟩
    rw [AdvocateDuties.mk.injEq,bool_equivalence _ c]
    simp; grind

def rightsAdvocate (p : Account) : Rule :=
  rule (advocateLaw p) (advocateRun p) (advocate_agrees p) ⟨p,true,false,true,14,40⟩

inductive PlanParticipant where
  | taxpayersRightsAdvocate | interestedPayerGroups | stateBar | californiaSocietyOfCPAs
  | boardOfEqualization | toxicSubstancesControl | resourcesRecyclingAndRecovery
  | fishAndWildlife | stateWaterResourcesControlBoard
  deriving Repr, DecidableEq, ToJson

def planParticipants (p : Account) : List PlanParticipant :=
  [.taxpayersRightsAdvocate,.interestedPayerGroups] ++ match p with
    | .sales => [.stateBar,.californiaSocietyOfCPAs]
    | .income => [.boardOfEqualization,.stateBar,.californiaSocietyOfCPAs]
    | .oil => [.fishAndWildlife]
    | .storage => [.stateWaterResourcesControlBoard]
    | .hazardous => [.toxicSubstancesControl]
    | .waste => [.resourcesRecyclingAndRecovery]
    | _ => []

inductive ResolutionMatter where
  | redeterminationPetition | refundClaim | amendedReturnRefundClaim | protest | appeal | other
  deriving Repr, DecidableEq, ToJson, FromJson

def expeditedMatters (p : Account) : List ResolutionMatter :=
  if p == .income then [.amendedReturnRefundClaim,.protest,.appeal]
  else [.redeterminationPetition,.refundClaim,.amendedReturnRefundClaim]

structure PendingMatter where
  account : Account
  matter : ResolutionMatter
  elapsedDays : Nat
  standardDaysUnderAgencyPlan : Nat
  deriving Repr, ToJson, FromJson

structure TimelinessPlan where
  developResolutionPlanWith : List PlanParticipant
  establishShorterProcessingAndStandardTimeFramesFor : List ResolutionMatter
  originalDevelopmentDeadlineJulyFirst1989 : Bool
  specialReviewRequired : Bool
  deriving Repr, DecidableEq, ToJson

def planRun (p : Account) (x : PendingMatter) : Outcome TimelinessPlan :=
  let matters := expeditedMatters p
  ordinaryWhen (x.account == p)
    ⟨planParticipants p, matters, p == .income || p == .sales,
     matters.contains x.matter && x.elapsedDays > x.standardDaysUnderAgencyPlan⟩

def planLaw (p : Account) (x : PendingMatter) : Outcome TimelinessPlan → Prop :=
  effectLaw (x.account = p) fun e =>
    e.developResolutionPlanWith = planParticipants p ∧
    e.establishShorterProcessingAndStandardTimeFramesFor = expeditedMatters p ∧
    (e.originalDevelopmentDeadlineJulyFirst1989 ↔ p ∈ [Account.sales,.income]) ∧
    (e.specialReviewRequired ↔ x.elapsedDays ≥ x.standardDaysUnderAgencyPlan+1 ∧
      x.matter ∈ e.establishShorterProcessingAndStandardTimeFramesFor)

theorem plan_agrees (p : Account) (x : PendingMatter) (y : Outcome TimelinessPlan) :
    planRun p x = y ↔ planLaw p x y := by
  apply effect_agrees
  · simp
  · rintro ⟨a,b,c,d⟩
    rw [TimelinessPlan.mk.injEq,bool_equivalence _ c,bool_equivalence _ d]
    simp; grind

def timeliness (p : Account) : Rule :=
  rule (planLaw p) (planRun p) (plan_agrees p)
    ⟨p,if p == .income then .appeal else .refundClaim,91,90⟩

theorem stay_extends_limit_only :
    advocateRun .emergencyPhone ⟨.emergencyPhone,false,true,false,14,40⟩ =
      .ordinary ⟨.directorOfDepartment,false,true,54,false⟩ ∧
    planRun .income ⟨.income,.protest,90,90⟩ =
      .ordinary ⟨planParticipants .income,expeditedMatters .income,true,false⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
