import TaxLaw.StatutoryCheck
import TaxLaw.MeasuredEarnings
import TaxLaw.ClergyService
import TaxLaw.CollectionNotice
import TaxLaw.DisasterDeclarationPeriods

namespace TaxLaw.CheckRecentFederal
open Lean StatutoryCheck
open California (Date)
open Definitions (Instructor)

def teach (q : Instructor) : Outcome Nat := .ordinary (Educator.allowed (Definitions.educator q))

def Deduct (q : Instructor) (y : Outcome Nat) :=
  let expense := q.pedagogicalCurriculumOrStudentDevelopment162 + q.qualifyingClassroomCost162
  let eligible := q.job = .teacherInstructorCounselorPrincipalAide ∧ q.facility = .stateRecognizedK12 ∧
     900 ≤ q.hours
  (eligible ∧ y = .ordinary (min (expense - q.taxFreeOrReimbursed) 300)) ∨
    (¬eligible ∧ y = .ordinary 0)

theorem before_preschool (q : Instructor) (y : Outcome Nat) : teach q = y ↔ Deduct q y := by
  cases f : q.facility <;>
    simp [teach,Deduct,Educator.allowed,Definitions.educator,Definitions.eligibleFacility,f,Nat.min_comm 300] <;> grind

def classroom : Instructor := ⟨.teacherInstructorCounselorPrincipalAide,.stateRecognizedK12,900,120,380,0,120⟩
def educator := rule Deduct teach before_preschool classroom

theorem preschool_change :
    teach classroom = .ordinary 300 ∧
    teach {classroom with facility := .earlyChildhood 3 true} = .ordinary 0 ∧
    Definitions.eligibleFacility 2026 (.earlyChildhood 3 true) = true := by decide +kernel

inductive Vocation where
  | ordainedCommissionedOrLicensed | memberWithoutPovertyVow | sciencePractitioner | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Petition where
  role : Vocation
  objectsOnReligiousConscienceOrPrinciples : Bool
  informedBody : Bool
  waivedBefore1967 : Bool
  verifiedAndApproved : Bool
  firstQualifyingEarningsYear : Nat
  secondYearExtendedReturnDeadline : Date
  application : Date
  laterRevocationFirstOrSecondYear : Option Bool
  deriving Repr, ToJson, FromJson

def program (p : Petition) : SE.Ministry :=
  ⟨p.role != .other && p.objectsOnReligiousConscienceOrPrinciples,
    p.role == .sciencePractitioner || p.informedBody,p.waivedBefore1967,p.verifiedAndApproved,
    p.firstQualifyingEarningsYear,p.secondYearExtendedReturnDeadline.stamp,p.application.stamp⟩

def dated (p : Petition) := p.application.valid && p.secondYearExtendedReturnDeadline.valid

def exempt (p : Petition) : Outcome Bool :=
  if dated p then .ordinary ((SE.irrevocableFrom (program p)).any (· ≤ 2025))
  else .needs "Check dates and extensions before evaluating Form 4361."

def Ministry (p : Petition) (y : Outcome Bool) :=
  let eligible := p.role ≠ .other ∧ (p.informedBody ∨ p.role = .sciencePractitioner) ∧
    p.objectsOnReligiousConscienceOrPrinciples ∧ ¬p.waivedBefore1967 ∧ p.verifiedAndApproved ∧
    p.firstQualifyingEarningsYear ≤ 2025 ∧ p.application.stamp ≤ p.secondYearExtendedReturnDeadline.stamp
  (¬dated p ∧ y = .needs "Check dates and extensions before evaluating Form 4361.") ∨
  (dated p ∧ ∃ b, (b = true ↔ eligible) ∧ y = .ordinary b)

theorem before_revocation (p : Petition) (y : Outcome Bool) : exempt p = y ↔ Ministry p y := by
  have active : (SE.irrevocableFrom (program p)).any (· ≤ 2025) ↔ p.role ≠ .other ∧
      (p.informedBody ∨ p.role = .sciencePractitioner) ∧ p.objectsOnReligiousConscienceOrPrinciples ∧
      ¬p.waivedBefore1967 ∧ p.verifiedAndApproved ∧ p.firstQualifyingEarningsYear ≤ 2025 ∧
      p.application.stamp ≤ p.secondYearExtendedReturnDeadline.stamp := by
    simp [SE.irrevocableFrom,program]
    grind
  simp only [Ministry,←active,exempt]
  cases (SE.irrevocableFrom (program p)).any (· ≤ 2025) <;> cases dated p <;> simp <;> exact eq_comm

def priest := rule Ministry exempt before_revocation
  ⟨.ordainedCommissionedOrLicensed,true,true,false,true,2024,⟨2026,4,15⟩,⟨2025,7,30⟩,some true⟩

theorem no_retroaction (p : Petition) (x : Option Bool) :
    exempt {p with laterRevocationFirstOrSecondYear := x} = exempt p := rfl

open CodeConstructionLaw (FederalEvent disasterExample disasterAct eligiblePlanStep)

structure Circumstances where
  event : FederalEvent
  dueDateDuringDisregardedFilingPeriod : Bool
  deriving Repr, ToJson, FromJson

structure Relief where
  separateMandatoryRange : Option (Date × Date)
  discretionaryRange : Option (Date × Date)
  treatFilingPeriodAsExtension6511b2A : Bool
  deriving Repr, ToJson, DecidableEq

def credible (x : FederalEvent) :=
  x.declared.valid2025 && x.earliestIncident.valid && x.refundClaim.all Date.valid

def rescue (p : Circumstances) : Outcome Relief :=
  let x := p.event
  if !credible x then .needs "Check incident, declaration and claim dates."
  else .ordinary ⟨CodeConstructionLaw.protectedPeriod x,CodeConstructionLaw.discretionaryDates x,
    p.dueDateDuringDisregardedFilingPeriod && CodeConstructionLaw.refundLookback x⟩

def automaticPeriod (x : FederalEvent) :=
  let start := x.earliestIncident
  let later := if start.stamp > x.declared.stamp then start else x.declared
  let length := if x.declared.stamp ≤ 20250724 then 60 else 120
  if x.majorDisasterAndStafford408 ∧
      (eligiblePlanStep x ∨ (disasterAct x.act ∧ Returns.personCovered x.person)) then
    some (start,California.Statute.plusDays length later) else none

theorem separate_period (x : FederalEvent) (h : credible x) :
    CodeConstructionLaw.protectedPeriod x = automaticPeriod x := by
  have dates : x.earliestIncident.valid ∧ x.declared.valid := by simp [credible, Date.valid2025] at h; grind
  simp [CodeConstructionLaw.protectedPeriod,CodeConstructionLaw.disasterInputs,Returns.mandatory,
    Returns.disasterPeriods,Returns.untilDay,Returns.extraDays,automaticPeriod,dates.1,dates.2]
  grind

def Emergency (p : Circumstances) (v : Outcome Relief) :=
  let x := p.event
  let claim := p.dueDateDuringDisregardedFilingPeriod ∧ CodeConstructionLaw.filingRelief x ∧
    ∃ d, x.refundClaim = some d ∧ d.valid ∧ 20251227 ≤ d.stamp
  (¬credible x ∧ v = .needs "Check incident, declaration and claim dates.") ∨
  (credible x ∧ ∃ b, (b = true ↔ claim) ∧
    v = .ordinary ⟨automaticPeriod x,CodeConstructionLaw.discretionaryDates x,b⟩)

theorem declaration_and_claim (p : Circumstances) (v : Outcome Relief) : rescue p = v ↔ Emergency p v := by
  have dates : (p.dueDateDuringDisregardedFilingPeriod && CodeConstructionLaw.refundLookback p.event) ↔
      p.dueDateDuringDisregardedFilingPeriod ∧ CodeConstructionLaw.filingRelief p.event ∧
      ∃ d, p.event.refundClaim = some d ∧ d.valid ∧ 20251227 ≤ d.stamp := by
    cases c : p.event.refundClaim <;>
      simp [CodeConstructionLaw.refundLookback,Returns.disasterPeriods,CodeConstructionLaw.disasterInputs,c] <;> grind
  cases h : credible p.event
  · simp [rescue,Emergency,h]
    exact eq_comm
  simp only [Emergency,rescue,←dates,separate_period _ h,h]
  cases (p.dueDateDuringDisregardedFilingPeriod && CodeConstructionLaw.refundLookback p.event) <;>
    simp <;> exact eq_comm

def emergency := rule Emergency rescue declaration_and_claim ⟨disasterExample 25,true⟩

inductive Method where
  | dwelling | usualBusiness | mailLastKnown | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Notice where
  assessment6203 : Date
  issued : Date
  due : Date
  extended : Option Date
  jeopardyFound : Bool
  asSoonAsPracticable : Bool
  method : Method
  statesAmountAndDemands : Bool
  liableAndUnpaid : Bool
  differentStatutoryRule : Bool
  deriving Repr, ToJson, FromJson

def form (n : Notice) : DueProcess.Demand :=
  ⟨n.assessment6203,n.issued,n.due,n.extended,n.jeopardyFound,
     n.asSoonAsPracticable && n.method != .other && n.statesAmountAndDemands⟩

def adequate (n : Notice) := n.assessment6203.valid && n.issued.valid && n.due.valid && n.extended.all Date.valid

def deliver (n : Notice) : Outcome DueProcess.Timing :=
  if !n.liableAndUnpaid || n.differentStatutoryRule then .outside
  else if adequate n then .ordinary (DueProcess.assessNotice (form n)) else .needs "Check the notice and tax dates."

def cutoff (n : Notice) :=
  if n.issued.stamp ≤ 20251226 then n.due else
    match n.extended with
    | some d => if d.stamp ≤ n.due.stamp then n.due else d
    | none => n.due

def standard (n : Notice) : DueProcess.Timing :=
  let deadline := California.Statute.plusDays 60 n.assessment6203
  let last := cutoff n
  let time := n.jeopardyFound || n.assessment6203.stamp ≥ last.stamp || n.issued.stamp > last.stamp
  ⟨decide (20251227 ≤ n.issued.stamp),last,deadline,!time,
    time && n.assessment6203.stamp ≤ n.issued.stamp && n.issued.stamp ≤ deadline.stamp &&
      (n.asSoonAsPracticable && n.method != .other && n.statesAmountAndDemands)⟩

def Demand (n : Notice) (v : Outcome DueProcess.Timing) :=
  let governing := n.liableAndUnpaid ∧ ¬n.differentStatutoryRule
  (¬governing ∧ v = .outside) ∨ (governing ∧
    ((adequate n ∧ v = .ordinary (standard n)) ∨ (¬adequate n ∧ v = .needs "Check the notice and tax dates.")))

theorem time_for_payment (n : Notice) (v : Outcome DueProcess.Timing) :
    deliver n = v ↔ Demand n v := by
  have date : (if n.issued.stamp > 20251226 then Remedy.laterDate n.due (n.extended.getD n.due)
      else n.due) = cutoff n := by
    cases h : n.extended <;> simp [cutoff,Remedy.laterDate,h] <;> grind
  have early (d : Date) : (!n.jeopardyFound && n.assessment6203.stamp < d.stamp && n.issued.stamp ≤ d.stamp) =
      !(n.jeopardyFound || n.assessment6203.stamp ≥ d.stamp || n.issued.stamp > d.stamp) := by
    cases n.jeopardyFound <;> simp
    by_cases a : n.assessment6203.stamp < d.stamp <;>
      by_cases b : n.issued.stamp ≤ d.stamp <;> simp [a,b] <;> omega
  have value : DueProcess.assessNotice (form n) = standard n := by
    have changeDate : (⟨2025,12,26⟩ : Date).stamp = 20251226 := rfl
    simp only [DueProcess.assessNotice,form,standard,changeDate,decide_eq_true_eq,date,early,Bool.not_not]
    rfl
  simp [deliver,Demand,value]
  grind

def postponed : Notice := ⟨⟨2025,12,22⟩,⟨2025,12,27⟩,⟨2025,12,23⟩,
  some ⟨2026,1,15⟩,false,true,.mailLastKnown,true,true,false⟩
def demand := rule Demand deliver time_for_payment postponed

theorem changed_issuance :
    (standard postponed).demandTooEarly ∧
    !(standard {postponed with issued := ⟨2025,12,26⟩}).demandTooEarly := by decide +kernel
end TaxLaw.CheckRecentFederal
