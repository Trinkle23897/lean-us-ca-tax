import TaxLaw.EquityAllocation
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
def proposal : Article "CA:99" :=
  ⟨direct (fun typicalNoticeReceiptWritten : Bool × Date × Date × Bool => typicalNoticeReceiptWritten.1)
    (fun (_,notice,receipt,requested) =>
     (California.Statute.plusDays 30 notice,California.Statute.plusDays 45 notice,
        California.Statute.plusDays (if requested then 90 else 60) receipt))⟩
def newService : Article "CA:99.01" :=
  ⟨direct (fun newlyServingAndAffectedGrowth : Bool × Nat => newlyServingAndAffectedGrowth.1)
    (fun q => (q.2,"Limit exchange to increment. Special district may negotiate. If another district fails to adopt, county board determines its exchange."))⟩
def earlierChange : Article "CA:99.2" :=
  ⟨onFacts (fun amend : Date × Date × Bool =>
    let (after1979Effective,initiated,express) := amend
    express || initiated.stamp ≥ after1979Effective.stamp)⟩
def fireService : Article "CA:99.03" :=
  ⟨direct (fun riversideFire25643 : Bool × City × Nat =>
    riversideFire25643.1 && riversideFire25643.2.1.county == "Riverside" && qualifies riversideFire25643.2.1)
   (fun q => ("May negotiate tax equity adjustment up to total exchanged",q.2.2))⟩
structure Swap where
  year : Nat
  coveredPartiesAndTerritory : Bool
  hearingsNoticesResolutionsConcurrenceAndNotification : Bool
  transferorServicesBefore : Nat
  transferorServicesAfter : Nat
  licensesChargesFeesAssessmentsBefore : Nat
  licensesChargesFeesAssessmentsAfter : Nat
  fundsAvailableNoServiceLoss : Bool
  noSchoolDecrease : Bool
  structuralFireSubjectTo6503_1 : Bool
  lawfulApprovedSupervisorsMajorityAndAgency : Bool
  venturaRegionalSanitation : Bool
  deriving Repr,ToJson,FromJson
def ratioOK (s : Swap) :=
  s.transferorServicesAfter > 0 && s.transferorServicesBefore > 0 &&
  s.licensesChargesFeesAssessmentsAfter*s.transferorServicesBefore ≤
     s.licensesChargesFeesAssessmentsBefore*s.transferorServicesAfter
def transferApproved (s : Swap) := s.year ≥ 1985 && s.coveredPartiesAndTerritory &&
   s.hearingsNoticesResolutionsConcurrenceAndNotification && ratioOK s && s.fundsAvailableNoServiceLoss &&
   s.noSchoolDecrease && (!s.structuralFireSubjectTo6503_1 || s.lawfulApprovedSupervisorsMajorityAndAgency)
def shared : Article "CA:99.02" :=
  ⟨direct transferApproved (fun _ => "Auditor adjusts allocations to reflect approved transfer")⟩
def sanitation : Article "CA:99.1" :=
  ⟨direct (fun s : Swap => s.venturaRegionalSanitation && s.year ≥ 1986 && s.coveredPartiesAndTerritory &&
      s.hearingsNoticesResolutionsConcurrenceAndNotification && ratioOK s)
     (fun _ => "Auditor adjusts prior allocation and applicable increment")⟩
def annexPlan (date : Date) (coveredConsentNoProjectNoSchoolLossEndSpecified : Bool) :=
   date.stamp < 20250101 && coveredConsentNoProjectNoSchoolLossEndSpecified
def annexation : Article "CA:99.3" :=
  ⟨direct (fun x : Date × Bool => annexPlan x.1 x.2)
     (fun _ => "May provide plan for splitting excess over base to consenting special district for disadvantaged unincorporated community")⟩
theorem expired (date : Date) (h : date.stamp ≥ 20250101) (consent : Bool) :
    annexPlan date consent = false := by simp [annexPlan,Nat.not_lt.mpr h]
theorem protect_school (p : Swap) (yes : transferApproved p) :
    p.noSchoolDecrease ∧ ratioOK p := by simp [transferApproved] at yes; grind
end TaxLaw.Allot
