import TaxLaw.CoveragePayment

namespace TaxLaw.EmployeePlan
open Lean SourceReading

-- §4980B(f)(2)(B)(i) ordinary maximum continuation periods.
-- Months run from the initial qualifying event. Exclude bankruptcy,
-- Medicare coordination, early termination and contracting extensions.
def cobraMonths (endJobOrHours timelyDisabled secondQualifyingEvent : Bool) :=
  if !endJobOrHours || secondQualifyingEvent then 36 else if timelyDisabled then 29 else 18
def premiumPercent (extendedDisabilityMonths : Bool) := if extendedDisabilityMonths then 150 else 102

inductive Violation where
  | cobra (typicalPrior : Nat) (publicOrChurch : Bool)
  | chapter100 (averagePrior openingWorkers : Nat) (issuerOnly insuranceSoleCause rule9811 : Bool)
  | pensionNotice
  deriving Repr, ToJson, FromJson, DecidableEq

def protectedPlan : Violation → Bool
  | .cobra n protectedType => n < 20 || protectedType
  | .chapter100 n k issuer sole maternity => 2 ≤ n && n ≤ 50 && 2 ≤ k && issuer && sole && !maternity
  | .pensionNotice => false

def beneficiaries (k : Violation) (persons : Nat) :=
  match k with
  | .cobra .. => min 2 persons
  | _ => persons
def annualLimitCents (k : Violation) (planOutlay : Nat) :=
  if k == .pensionNotice then 50000000 else min 50000000 (10*planOutlay)

-- One employer, one federal noncompliance period during 2025,
-- same days per affected person, one event and no previous penalties.
structure Defaults where
  rule : Violation
  liableWorkers : Nat
  noncompliantDays : Nat
  periodsOfDiligentIgnoranceAccepted : Nat
  reasonableWithoutNeglect : Bool
  diligentGivingPensionNotice : Bool
  curedWithinThirtyIncludingKnowledgeDay : Bool
  notCorrectedBeforeExamAndOccurredInExamPeriod : Bool
  moreThanDeMinimis : Bool
  priorYearGroupCost : Nat
  waiverActuallyGrantedCents : Nat
  liableSingleEmployerEventCapAndDaysVerifiedNoChurchException : Bool
  deriving Repr,ToJson,FromJson
def excused (q : Defaults) :=
  if q.rule == .pensionNotice then q.diligentGivingPensionNotice else q.reasonableWithoutNeglect
structure DailyCost where
  planExempt : Bool
  rawExposureCents : Nat
  preliminaryCents : Nat
  examinationFloorCents : Nat
  annualLimit? : Option Nat
  beforeWaiverCents : Nat
  remainingCents : Nat
  deriving Repr,ToJson,DecidableEq
def daily (q : Defaults) : DailyCost :=
  let k := q.rule
  let rate := 10000*beneficiaries k q.liableWorkers
  let raw := rate*q.noncompliantDays
  let timely := excused q && q.curedWithinThirtyIncludingKnowledgeDay
  let first := if timely then 0 else rate*(q.noncompliantDays-q.periodsOfDiligentIgnoranceAccepted)
  let audited := k != .pensionNotice && q.notCorrectedBeforeExamAndOccurredInExamPeriod
  let floor := if audited then min raw (q.liableWorkers*(if q.moreThanDeMinimis then 1500000 else 250000)) else 0
  let limit := if excused q then some (annualLimitCents k q.priorYearGroupCost) else none
  let total := if protectedPlan k then 0 else min (limit.getD raw) (max first floor)
  let waived := if q.reasonableWithoutNeglect then q.waiverActuallyGrantedCents else 0
  ⟨protectedPlan k,raw,first,floor,limit,total,total-waived⟩

def form8928 (q : Defaults) : Except String DailyCost := do
  let r := daily q
  if !q.liableSingleEmployerEventCapAndDaysVerifiedNoChurchException ||
      q.noncompliantDays > 365 || q.periodsOfDiligentIgnoranceAccepted > q.noncompliantDays ||
      q.waiverActuallyGrantedCents > r.beforeWaiverCents ||
      (q.waiverActuallyGrantedCents > 0 && !q.reasonableWithoutNeglect) then
    throw "Verify failure, triggering duties, investigation dates, ignorance accepted, days, annual limits and actual relief. Review multiple events, third parties and §4980D church plans separately."
  return r
def cobra : Article "US:4980B" :=
  ⟨direct (fun q => match q.rule with | .cobra .. => true | _ => false) daily⟩
def groupHealth : Article "US:4980D" :=
  ⟨direct (fun q => match q.rule with | .chapter100 .. => true | _ => false) daily⟩
def amendmentNotice : Article "US:4980F" := ⟨direct (fun q => q.rule == .pensionNotice) daily⟩

theorem insured_exception (n k : Nat) (l : 2 ≤ n) (h : n ≤ 50) (a : 2 ≤ k) :
    protectedPlan (.chapter100 n k true true false) ∧
    protectedPlan (.chapter100 n k true true true) = false := by simp [protectedPlan,l,h,a]
theorem effective_correction (q : Defaults) (d : excused q)
    (t : q.curedWithinThirtyIncludingKnowledgeDay) (a : q.notCorrectedBeforeExamAndOccurredInExamPeriod = false) :
    (daily q).remainingCents = 0 := by simp [daily,d,t,a]
theorem two_per_event (people avg : Nat) (b : Bool) :
    beneficiaries (.cobra avg b) people ≤ 2 := by simp only [beneficiaries]; omega

-- §4980C(c)(2),(3),(d). Count distinct (contract,insured,day)
-- tuples, not one assessment for every overlapping violation.
def longTermOK (approvedDaysToDeliver daysToGiveReasons daysToMakeInfoAvailable : Nat)
    (qualifiedDisclosurePolicyAndOutline otherRequirements : Bool) :=
  approvedDaysToDeliver ≤ 30 && daysToGiveReasons ≤ 60 && daysToMakeInfoAvailable ≤ 60 &&
    qualifiedDisclosurePolicyAndOutline && otherRequirements
def policyPenalty (daysPairs : List (Nat × Nat × Nat)) (grantedForReasonableCause : Nat) :=
  100*daysPairs.eraseDups.length-grantedForReasonableCause
def longCare : Article "US:4980C" :=
  ⟨direct (fun _ => true) (fun p : List (Nat × Nat × Nat) × Nat => policyPenalty p.1 p.2)⟩

def afterExam (audited : Bool) : Defaults :=
  ⟨.cobra 20 false,3,70,60,true,false,true,audited,false,700000,0,true⟩
def insurerIssue (maternity : Bool) : Defaults :=
  {afterExam false with rule := .chapter100 20 20 true true maternity, curedWithinThirtyIncludingKnowledgeDay := false}
def planNotice : Defaults :=
  {afterExam true with rule := .pensionNotice,liableWorkers := 100,diligentGivingPensionNotice := true,
                         curedWithinThirtyIncludingKnowledgeDay := false,periodsOfDiligentIgnoranceAccepted := 0}
end TaxLaw.EmployeePlan
