import TaxLaw.CheckCaliforniaAgency

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive RevenueUse where
  | evaluateIndividualEmployeeOrOfficer
  | imposeOrSuggestRevenueQuotaOrGoal
  | imposeOrSuggestOtherProductionQuotaOrGoal
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive RevenueMeasure where
  | totalAssessedOrCollected | partialAssessedOrCollected | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure EmployeePerformance where
  account : Account
  metric : RevenueMeasure
  useOfMetric : RevenueUse
  goalConcernsAccountsReceivable : Bool
  developedEvaluationOfIndividualContactWithTaxpayers : Bool
  implemented : Bool
  coordinatedBothWithRightsAdvocate : Bool
  reportedImplementationInAnnualLegislativeReport : Bool
  deriving Repr, ToJson, FromJson

inductive Certification where
  | annualReportUnderGovernment15616 | annualLetterToLegislature
  deriving Repr, DecidableEq, ToJson

structure RevenueLimits where
  useProhibited : Bool
  expresslyProtectsProductivityAndEfficientTimeGoalsAndEvaluation : Bool
  certifyNoProhibitedUse : Certification
  deriving Repr, DecidableEq, ToJson

def revenueRun (p : Account) (x : EmployeePerformance) : Outcome RevenueLimits :=
  let amount := x.metric == .totalAssessedOrCollected ||
    ((p == .income || p == .feeCollection) && x.metric == .partialAssessedOrCollected)
  let qualified := p != .income && p != .feeCollection && p != .oil
  let quota := x.useOfMetric == .imposeOrSuggestRevenueQuotaOrGoal ||
    (p != .sales && x.useOfMetric == .imposeOrSuggestOtherProductionQuotaOrGoal)
  ordinaryWhen (x.account == p)
    ⟨amount && (x.useOfMetric == .evaluateIndividualEmployeeOrOfficer ||
       (quota && !(qualified && x.goalConcernsAccountsReceivable))),
     qualified,if p == .income then .annualLetterToLegislature else .annualReportUnderGovernment15616⟩

def revenueLaw (p : Account) (x : EmployeePerformance) : Outcome RevenueLimits → Prop :=
  let noException := p ∈ [Account.oil,.feeCollection,.income]
  effectLaw (p = x.account) fun r =>
    (r.useProhibited ↔
      (x.metric = .totalAssessedOrCollected ∨ (x.metric = .partialAssessedOrCollected ∧
        p ∈ [Account.feeCollection,.income])) ∧
      (((noException ∨ ¬x.goalConcernsAccountsReceivable) ∧
         ((x.useOfMetric = .imposeOrSuggestOtherProductionQuotaOrGoal ∧ p ≠ .sales) ∨
          x.useOfMetric = .imposeOrSuggestRevenueQuotaOrGoal)) ∨
        x.useOfMetric = .evaluateIndividualEmployeeOrOfficer)) ∧
    (r.expresslyProtectsProductivityAndEfficientTimeGoalsAndEvaluation ↔ ¬noException) ∧
    ((p ≠ .income ∧ r.certifyNoProhibitedUse = .annualReportUnderGovernment15616) ∨
      (p = .income ∧ r.certifyNoProhibitedUse = .annualLetterToLegislature))

theorem revenue_agrees (p : Account) (x : EmployeePerformance) (y : Outcome RevenueLimits) :
    revenueRun p x = y ↔ revenueLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,c⟩
    rw [RevenueLimits.mk.injEq,bool_equivalence _ a,bool_equivalence _ b]
    simp; grind

structure PerformanceDuty where
  mustDevelopAndImplementContactEvaluationWithAdvocate : Bool
  mustReportImplementationAnnuallyToLegislature : Bool
  programAndReportingRequirementsMet : Bool
  deriving Repr, DecidableEq, ToJson

def performanceRun (p : Account) (x : EmployeePerformance) : Outcome PerformanceDuty :=
  let report := p == .sales || p == .income
  ordinaryWhen (x.account == p)
    ⟨true,report,x.developedEvaluationOfIndividualContactWithTaxpayers && x.implemented &&
     x.coordinatedBothWithRightsAdvocate && (!report || x.reportedImplementationInAnnualLegislativeReport)⟩

def performanceLaw (p : Account) (x : EmployeePerformance) : Outcome PerformanceDuty → Prop :=
  effectLaw (x.account = p) fun e =>
    e.mustDevelopAndImplementContactEvaluationWithAdvocate ∧
    (e.mustReportImplementationAnnuallyToLegislature ↔ p ∈ [Account.income,.sales]) ∧
    (e.programAndReportingRequirementsMet ↔ x.coordinatedBothWithRightsAdvocate ∧ x.implemented ∧
      x.developedEvaluationOfIndividualContactWithTaxpayers ∧
      (e.mustReportImplementationAnnuallyToLegislature → x.reportedImplementationInAnnualLegislativeReport))

theorem performance_agrees (p : Account) (x : EmployeePerformance) (y : Outcome PerformanceDuty) :
    performanceRun p x = y ↔ performanceLaw p x y := by
  apply effect_agrees
  · simp
  · rintro ⟨a,b,c⟩
    rw [PerformanceDuty.mk.injEq,bool_equivalence _ b,bool_equivalence _ c]
    simp; grind

def quotaSample (p : Account) : EmployeePerformance :=
  ⟨p,.totalAssessedOrCollected,.imposeOrSuggestRevenueQuotaOrGoal,true,true,true,true,false⟩

def revenueLimits (p : Account) : Rule :=
  rule (revenueLaw p) (revenueRun p) (revenue_agrees p) (quotaSample p)

def performance (p : Account) : Rule :=
  rule (performanceLaw p) (performanceRun p) (performance_agrees p) (quotaSample p)

theorem no_accounts_receivable_exception_for_oil :
    revenueRun .sales (quotaSample .sales) = .ordinary ⟨false,true,.annualReportUnderGovernment15616⟩ ∧
    revenueRun .oil (quotaSample .oil) = .ordinary ⟨true,false,.annualReportUnderGovernment15616⟩ ∧
    performanceRun .income (quotaSample .income) = .ordinary ⟨true,true,false⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
