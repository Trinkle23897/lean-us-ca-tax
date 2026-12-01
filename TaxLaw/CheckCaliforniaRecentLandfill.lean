import TaxLaw.CheckCaliforniaDeficiencyService

namespace TaxLaw.CheckCalifornia.Recent
open Lean StatutoryCheck

open California (Date)

structure NearbyProperty where
  fromLandfillCenterFeet : Nat
  assessedBeforeCents : Nat
  assessedAfterRecognizingEventCents : Nat
  paidAtHigherAssessment : Bool
  redemptionPlan : Bool
  escapeAssessmentInstallmentPlan : Bool
  allRequiredPaymentsThroughJanuary7Timely : Bool
  deriving Repr, ToJson, FromJson

structure Orders where
  mustReassessFromLienDate : Date
  sendValueChangeNoticeForDecreaseCents : Nat
  mustDescribeRefundClaimRight : Bool
  protectRedemptionPlanFromDefaultUntil : Option Date
  suspendEscapeTaxAndBarCollectionAndDelinquencyUntil : Option Date
  deriving Repr, DecidableEq, ToJson

def resumes : Date := ⟨2030,4,10⟩

def paused (x : NearbyProperty) (plan : Bool) :=
  if plan && x.allRequiredPaymentsThroughJanuary7Timely then some resumes else none

def protectedUntil (x : NearbyProperty) (plan : Bool) (d : Option Date) : Prop :=
  ∀ t, d = some t ↔ t = resumes ∧ x.allRequiredPaymentsThroughJanuary7Timely ∧ plan

theorem pause_agrees (x : NearbyProperty) (plan : Bool) (d : Option Date) :
    paused x plan = d ↔ protectedUntil x plan d := by
  rw [option_iff_some]; unfold protectedUntil paused
  cases plan <;> cases x.allRequiredPaymentsThroughJanuary7Timely <;> simp [eq_comm]

def nearbyRun (x : NearbyProperty) : Outcome Orders :=
  recordWhen (x.fromLandfillCenterFeet ≤ 26400)
    (x.assessedAfterRecognizingEventCents ≤ x.assessedBeforeCents)
    "Reconcile the two values after accounting for the event's effect."
    ⟨⟨2022,1,1⟩,x.assessedBeforeCents-x.assessedAfterRecognizingEventCents,
    x.paidAtHigherAssessment && x.assessedAfterRecognizingEventCents < x.assessedBeforeCents,
    paused x x.redemptionPlan,paused x x.escapeAssessmentInstallmentPlan⟩

def nearbyLaw (x : NearbyProperty) :=
  recordLaw (x.fromLandfillCenterFeet ≤ 5*5280)
    (x.assessedBeforeCents ≥ x.assessedAfterRecognizingEventCents)
    "Reconcile the two values after accounting for the event's effect." fun (v : Orders) =>
    v.mustReassessFromLienDate = ⟨2022,1,1⟩ ∧
    v.sendValueChangeNoticeForDecreaseCents = x.assessedBeforeCents - x.assessedAfterRecognizingEventCents ∧
    (v.mustDescribeRefundClaimRight ↔ v.sendValueChangeNoticeForDecreaseCents > 0 ∧ x.paidAtHigherAssessment) ∧
    protectedUntil x x.redemptionPlan v.protectRedemptionPlanFromDefaultUntil ∧
    protectedUntil x x.escapeAssessmentInstallmentPlan v.suspendEscapeTaxAndBarCollectionAndDelinquencyUntil

theorem nearby_agrees (x : NearbyProperty) (y : Outcome Orders) :
    nearbyRun x = y ↔ nearbyLaw x y := by
  apply record_agrees
  · simp
  · simp
  · rintro ⟨d,v,b,p,e⟩
    rw [Orders.mk.injEq,bool_equivalence _ b]
    simp [←pause_agrees]; grind

def canyonPlans : Rule := rule nearbyLaw nearbyRun nearby_agrees
  ⟨26400,46000000,42500000,true,true,true,true⟩

inductive Reason where
  | reasonable (beyondControl ordinaryCare willfulNeglect : Bool)
  | accidentalShortage (noticeMailed : Date)
  | courtOrder
  | shelterHardship (governorOrRelevantLocalHealthOfficer enforceable everyoneExceptEssentials : Bool)
  | canyonHardship (specificEvent imminentAndSubstantialEndangermentOrder : Bool)
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Delinquency where
  reasonFound : Reason
  firstDelinquent : Date
  fullPrincipalPayment : Option Date
  deriving Repr, ToJson, FromJson

def juneEnd (d : Date) (years : Nat) : Date :=
  ⟨d.year + (if d.month ≤ 6 then 0 else 1) + years,6,30⟩

def byDay (x : Delinquency) (d : Date) :=
  x.fullPrincipalPayment.any (fun t => t.stamp ≤ d.stamp)

def excuse (x : Delinquency) : Bool :=
  match x.reasonFound with
  | .reasonable beyond care willful => beyond && care && !willful && byDay x (juneEnd x.firstDelinquent 4)
  | .accidentalShortage day => byDay x (California.Statute.plusDays 10 day)
  | .courtOrder => true
  | .shelterHardship authority law scope => authority && law && scope && byDay x (juneEnd x.firstDelinquent 0)
  | .canyonHardship event order => event && order && byDay x (juneEnd x.firstDelinquent 4)
  | .other => false

def mayCancel (x : Delinquency) : Prop :=
  x.reasonFound = .courtOrder ∨
  ∃ p, x.fullPrincipalPayment = some p ∧
    (((x.reasonFound = .reasonable true true false ∨ x.reasonFound = .canyonHardship true true) ∧
      p.stamp ≤ (juneEnd x.firstDelinquent 4).stamp) ∨
     (x.reasonFound = .shelterHardship true true true ∧ p.stamp ≤ (juneEnd x.firstDelinquent 0).stamp) ∨
     (∃ d, x.reasonFound = .accidentalShortage d ∧ p.stamp ≤ (California.Statute.plusDays 10 d).stamp))

theorem excuse_agrees (x : Delinquency) : excuse x ↔ mayCancel x := by
  unfold excuse mayCancel byDay
  cases x.reasonFound <;> cases x.fullPrincipalPayment <;> simp <;> grind

def datesOK (x : Delinquency) :=
  x.firstDelinquent.valid && x.fullPrincipalPayment.all (·.valid) &&
    match x.reasonFound with
    | .accidentalShortage d => d.valid && x.fullPrincipalPayment.all (fun p => d.stamp ≤ p.stamp)
    | _ => true

def reasonRun (x : Delinquency) :=
  recordWhen true (datesOK x) "Supply valid delinquency, mailing and payment dates." (excuse x)

def reasonLaw (x : Delinquency) :=
  recordLaw True (datesOK x) "Supply valid delinquency, mailing and payment dates."
    fun (b : Bool) => (b ↔ mayCancel x)

theorem reason_agrees (x : Delinquency) (y : Outcome Bool) :
    reasonRun x = y ↔ reasonLaw x y := by
  apply record_agrees
  · simp
  · rfl
  · intro b; rw [bool_equivalence,excuse_agrees]

def cancellation : Rule := rule reasonLaw reasonRun reason_agrees
  ⟨.canyonHardship true true,⟨2025,6,29⟩,some ⟨2029,6,30⟩⟩

theorem four_fiscal_years :
    juneEnd ⟨2025,6,30⟩ 4 = ⟨2029,6,30⟩ ∧ juneEnd ⟨2025,7,1⟩ 4 = ⟨2030,6,30⟩ :=
  by decide +kernel

end TaxLaw.CheckCalifornia.Recent
