import TaxLaw.CheckCaliforniaAuditSelection

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

inductive AuditStep where
  | period | transactions | transactionsOrActivities | liabilityProcedures | recordsForReview
  | transactionSchedule | transactionOrActivitySchedule | completionPeriod
  | liabilityAndInterestPaymentPeriod | additionalRequirements
  deriving Repr, DecidableEq, ToJson, FromJson

def schedule (p : Account) (additional : Bool) : List AuditStep :=
  let activities := [Account.hazardous,.waste,.oil,.storage,.feeCollection].contains p
  [.period, if activities then .transactionsOrActivities else .transactions,
   .liabilityProcedures, .recordsForReview,
   if activities then .transactionOrActivitySchedule else .transactionSchedule,
   .completionPeriod,.liabilityAndInterestPaymentPeriod] ++
   (if additional then [.additionalRequirements] else [])

inductive AuditMaterial where
  | books | records | papers | equipment | meters | returns | computations
  deriving Repr, DecidableEq, ToJson, FromJson

def materials (p : Account) (agencyPowers : Bool) : List AuditMaterial :=
  match p with
  | .energy => [.records,.meters,.equipment]
  | .emergencyPhone => [.records,.returns]
  | .cigarettes | .useFuel => [.books,.papers,.records,.equipment]
  | .sales => if agencyPowers then [.books,.papers,.records,.equipment] else [.books,.records,.equipment]
  | .diesel => [.books,.records,.equipment]
  | _ => [.books,.records]

/-- The record for one selection and the ensuing audit period. A supplied
    category means all material in that category, including all computations. -/
structure AuditWork where
  account : Account
  role : AuditActor
  selectedByAgency : Bool
  additionalCriteriaImposed : Bool
  agencyIdentified : List AuditStep
  examinedForUnreportedLiability : List AuditMaterial
  madeAvailableForVerification : List AuditMaterial
  deriving Repr, ToJson, FromJson

structure AuditDuties where
  agencyMustIdentify : List AuditStep
  participantMustReviewForUnreportedLiability : List AuditMaterial
  participantMustMakeAvailable : List AuditMaterial
  agencyRequirementsIdentified : Bool
  examinationComplete : Bool
  disclosureComplete : Bool
  sameInformationRequiredInOtherAudits : Bool
  deriving Repr, DecidableEq, ToJson

def includesAll {α} [DecidableEq α] (provided needed : List α) : Bool :=
  needed.all provided.contains

theorem includesAll_iff {α} [DecidableEq α] (haveItems required : List α) :
    includesAll haveItems required = true ↔ ∀ v ∈ required, v ∈ haveItems := by simp [includesAll,List.all_eq_true]

def workRun (p : Account) (x : AuditWork) : Outcome AuditDuties :=
  let identify := schedule p x.additionalCriteriaImposed
  let review := materials p false
  let disclose := .computations :: review.filter x.examinedForUnreportedLiability.contains
  ordinaryWhen (x.account == p && (actors p).contains x.role && x.selectedByAgency)
    ⟨identify,review,disclose,includesAll x.agencyIdentified identify,
      includesAll x.examinedForUnreportedLiability review,
      includesAll x.madeAvailableForVerification disclose,true⟩

def workLaw (p : Account) (x : AuditWork) : Outcome AuditDuties → Prop :=
  effectLaw (x.selectedByAgency ∧ x.role ∈ actors p ∧ p = x.account) fun d =>
    d.agencyMustIdentify = schedule p x.additionalCriteriaImposed ∧
    d.participantMustReviewForUnreportedLiability = materials p false ∧
    d.participantMustMakeAvailable = .computations ::
      d.participantMustReviewForUnreportedLiability.filter x.examinedForUnreportedLiability.contains ∧
    (d.agencyRequirementsIdentified ↔ ∀ t ∈ d.agencyMustIdentify, t ∈ x.agencyIdentified) ∧
    (d.examinationComplete ↔ ∀ t ∈ d.participantMustReviewForUnreportedLiability,
       t ∈ x.examinedForUnreportedLiability) ∧
    (d.disclosureComplete ↔ AuditMaterial.computations ∈ x.madeAvailableForVerification ∧
       ∀ t ∈ d.participantMustReviewForUnreportedLiability,
         t ∈ x.examinedForUnreportedLiability → t ∈ x.madeAvailableForVerification) ∧
    d.sameInformationRequiredInOtherAudits

theorem work_agrees (p : Account) (x : AuditWork) (y : Outcome AuditDuties) :
    workRun p x = y ↔ workLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨i,m,ds,a,b,c,d⟩
    rw [AuditDuties.mk.injEq,bool_equivalence _ a,bool_equivalence _ b,bool_equivalence _ c]
    simp [includesAll_iff]
    grind

def work (p : Account) : Rule :=
  rule (workLaw p) (workRun p) (work_agrees p)
    ⟨p,auditRole p,true,false,schedule p false,materials p false,[.computations]⟩

structure AuditExamination where
  account : Account
  role : AuditActor
  assertedPowerUnderRTC : Nat
  requested : AuditMaterial
  deriving Repr, ToJson, FromJson

inductive ReservedPower where
  | managedAuditDoesNotLimitExamination (rtc : Nat)
  | managedAuditDoesNotLimitInspectionAndAudit (rtc : Nat)
  deriving Repr, DecidableEq, ToJson

def examinationRun (p : Account) (n : Nat) (x : AuditExamination) : Outcome ReservedPower :=
  resolveCases (x.account == p && (actors p).contains x.role && x.assertedPowerUnderRTC == n &&
    (materials p true).contains x.requested) (p == .emergencyPhone)
    (.managedAuditDoesNotLimitExamination n) (.managedAuditDoesNotLimitInspectionAndAudit n)

def examinationLaw (p : Account) (n : Nat) (x : AuditExamination) : Outcome ReservedPower → Prop :=
  legalCases (x.requested ∈ materials p true ∧ x.role ∈ actors p ∧ p = x.account ∧ n = x.assertedPowerUnderRTC)
    (p = .emergencyPhone) (.managedAuditDoesNotLimitExamination n) (.managedAuditDoesNotLimitInspectionAndAudit n)

theorem examination_agrees (p : Account) (n : Nat) (x : AuditExamination) (y : Outcome ReservedPower) :
    examinationRun p n x = y ↔ examinationLaw p n x y := by
  apply cases_agree
  · simp; grind
  · simp

def examination (p : Account) (n : Nat) : Rule :=
  rule (examinationLaw p n) (examinationRun p n) (examination_agrees p n) ⟨p,auditRole p,n,.records⟩

theorem agency_can_examine_papers :
    AuditMaterial.papers ∉ materials .sales false ∧
    examinationRun .sales 7054 ⟨.sales,.taxpayer,7054,.papers⟩ =
      .ordinary (.managedAuditDoesNotLimitExamination 7054) ∧
    examinationRun .emergencyPhone 41130 ⟨.emergencyPhone,.seller,41130,.returns⟩ =
      .special (.managedAuditDoesNotLimitInspectionAndAudit 41130) := by decide +kernel

theorem disclosure_can_precede_complete_examination :
    workRun .oil ⟨.oil,.feePayer,true,false,schedule .oil false,[.books],[.computations,.books]⟩ =
      .ordinary ⟨schedule .oil false,[.books,.records],[.computations,.books],true,false,true,true⟩ :=
    by decide +kernel

end TaxLaw.CheckCalifornia
