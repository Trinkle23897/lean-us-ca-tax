import TaxLaw.Procedure
namespace TaxLaw.Procedure
open California Lean

inductive Account where
  | taxpayer | fee | utility | serviceOrSeller
  deriving DecidableEq

structure Administration where
  qualifyingRole : Account
  efficiencyAndMaximumEffectiveness : Bool
  voluntaryForPayer : Bool

def managed (who : Account) : Rule Unit Administration :=
  all (fun _ => ⟨who,true,true⟩)

structure Application where
  fewExemptions : Bool
  fewClearlyDefinedIssues : Bool
  subjectToThisPart : Bool
  agrees : Bool
  hasResourcesToComply : Bool
  subjectUnder : List String
  deriving Repr, ToJson, FromJson

-- Where specified, the levy must be from one of the named
-- external code sections. These are NECESSARY conditions.
def criteria (required : List String) (x : Application) :=
  x.fewExemptions && x.fewClearlyDefinedIssues && x.agrees && x.hasResourcesToComply &&
    (if required.isEmpty then x.subjectToThisPart else required.any x.subjectUnder.contains)

def enrol (underLaw : List String) : Rule Application Bool := all (criteria underLaw)

theorem voluntary (required : List String) (x : Application) (n : x.agrees = false) :
    criteria required x = false := by simp [criteria,n]

inductive Material where
  | records | books | papers | equipment | meters | returns
  deriving DecidableEq, Repr, FromJson, ToJson
inductive Instruction where
  | coveredPeriod | coveredTransactions | coveredTransactionsOrActivities
  | testing | identifyRecords | scheduleReview | completionPeriod | paymentPeriod | otherRequiredCriteria

structure AuditDuties where
  agencyMustSpecify : List Instruction
  checkUnreportedThenProduceForVerification : List Material
  produceAllComputations : Bool
  sameInformationAsOrdinaryAudit : Bool

def auditDuties (activities : Bool) (records : List Material) : Rule Bool AuditDuties :=
  whenTrue id (fun _ =>
    ⟨[.coveredPeriod,if activities then .coveredTransactionsOrActivities else .coveredTransactions,
      .testing,.identifyRecords,.scheduleReview,.completionPeriod,.paymentPeriod,.otherRequiredCriteria],
     records,true,true⟩)

-- No restriction here on this separate authority to examine.
def unrestricted (xref : String) (records : List Material) : Rule Unit (String × List Material) :=
  all (fun _ => (xref,records))

structure AuditEnd where
  requirementsSatisfied : Bool
  completed : Bool
  verifiedByAgency : Bool
  liabilityWithinAuditPeriod : Bool
  unpaidCents : Nat
  ratePPMForPeriod : Nat
  lastDaySetByAgency : Date
  deriving Repr, FromJson, ToJson

def reduced (a : AuditEnd) :=
  a.requirementsSatisfied && a.completed && a.verifiedByAgency && a.liabilityWithinAuditPeriod

structure AuditBill where
  halfRate : Bool
  interestCents : Nat
  balanceCents : Nat
  auditPaymentDeadline : Option Date
  agencyMayProceedBecauseRequirementsFailed : Bool
  deriving DecidableEq, Repr, ToJson

def billed (a : AuditEnd) (half : Bool) : AuditBill :=
  -- Divide by twice the nominal denominator. Do not truncate an
  -- odd rate or halve a rounded bill. One supplied accrual period.
  let product := a.unpaidCents*a.ratePPMForPeriod
  let due := if half then (product+1000000)/2000000 else (product+500000)/1000000
  ⟨half,due,a.unpaidCents+due,if half then some a.lastDaySetByAgency else none,!a.requirementsSatisfied⟩

def auditEnd : Rule AuditEnd AuditBill :=
  overridden reduced (fun a => billed a false) (fun a => billed a true)

theorem only_after_review (x : AuditEnd) :
    (branch auditEnd x).halfRate = true ↔
      x.requirementsSatisfied ∧ x.completed ∧ x.verifiedByAgency ∧ x.liabilityWithinAuditPeriod := by
  unfold branch auditEnd overridden reduced; split <;> simp_all [billed] <;> grind

theorem halves_before_rounding (x : AuditEnd) :
    (billed x true).interestCents ≤ (billed x false).interestCents ∧
      (billed x false).interestCents ≤ 2*(billed x true).interestCents+1 ∧
      2*(billed x true).interestCents ≤ (billed x false).interestCents+1 := by
  simp only [billed,ite_true,Bool.false_eq_true,ite_false]; omega

structure SalesAudit where
  application : Application
  actuallySelected : Bool
  agencyIdentifiedAllItems : Bool
  checkedAndOffered : List Material
  providedAllComputations : Bool
  stage : AuditEnd
  deriving Repr, FromJson, ToJson

structure SalesAnalysis where
  meetsPrerequisites : Bool
  selected : Bool
  missing : List Material
  auditBill : AuditBill
  deriving DecidableEq, Repr, ToJson

def salesMaterial : List Material := [.books,.records,.equipment]

def salesAudit (x : SalesAudit) : Except String SalesAnalysis := do
  let viable := criteria [] x.application
  let missing := if x.actuallySelected then
    salesMaterial.filter (fun m => !x.checkedAndOffered.contains m) else []
  let supported := x.actuallySelected && missing.isEmpty &&
    x.agencyIdentifiedAllItems && x.providedAllComputations
  if (x.actuallySelected && !viable) || (x.stage.requirementsSatisfied && !supported) ||
      (!x.actuallySelected && (x.stage.completed || x.stage.verifiedByAgency)) ||
      !x.stage.lastDaySetByAgency.valid then
    throw "Check §7076 selection, audit duties, agency verification and payment period"
  let a := branch auditEnd x.stage
  return ⟨viable,x.actuallySelected,missing,
    {a with agencyMayProceedBecauseRequirementsFailed :=
      x.actuallySelected && a.agencyMayProceedBecauseRequirementsFailed}⟩

def verifiedSales (verified : Bool) : SalesAudit :=
  ⟨⟨true,true,true,true,true,[]⟩,true,true,salesMaterial,true,
   ⟨true,true,verified,true,2500000,90000,⟨2026,2,27⟩⟩⟩

-- Rights of taxpayers. Distinct procedural and financial effects.
structure Stay where
  irreparableLossPastOrFuture : Bool
  stayPending : Bool

structure Duties where
  establishAdvocateReportingToExecutiveOfficer : Bool
  facilitateComplaintsIncludingTreatment : Bool
  advocateOrDesigneeMustStay : Bool
  tollLimitations : Bool
  changesAccruingInterestOrPenalty : Bool

def advocate : Rule Stay Duties :=
  all (fun a => ⟨true,true,a.irreparableLossPastOrFuture,a.stayPending,false⟩)

inductive Use where
  | evaluateIndividualByRevenue | productionQuotaOrGoal (receivables : Bool)
  | productivityAndUseOfTime
def forbiddenUse : Use → Bool
  | .evaluateIndividualByRevenue => true
  | .productionQuotaOrGoal r => !r
  | .productivityAndUseOfTime => false

def quota : Rule Use (Bool × String) :=
  all (fun u => (forbiddenUse u,"Agency must certify permitted use in annual Government Code §15616 report"))

def contactReview := all (fun _ : Unit =>
  "Develop and implement evaluation of individual officers' and employees' taxpayer contacts with Rights Advocate")

def promptCases : Rule (Nat × Nat) (String × Bool) :=
  all (fun p => ("With Advocate and taxpayer groups set standards and plan faster petitions and refunds",
    decide (p.1 > p.2))) -- special review above the standard time

inductive Notification where
  | firstAudit | proposedAddition | subsequentDue | otherSubstantive | annualMailedBulletin | other
  deriving DecidableEq

def plainLanguage : Rule (Notification × Bool) (String × Bool) :=
  all (fun n =>
    ("Prepare and publish simple comprehensive statements of procedures, remedies, rights and duties",
     n.1 == .annualMailedBulletin || (n.1 != .other && n.2)))

def publicEducation : Rule (Bool × Bool) (List String × Bool) :=
  all (fun p => (["Implement education including new registrants and audit/compliance staff",
    "Simplified written communications to new registrants","Participate in agency seminars",
    "Revise explanations of common errors","Continuing staff education on new law and inconsistent administration"],
     p.1 && p.2)) -- prohibited electronic use of a board member's or Controller's voice, image or name

structure Conference where
  staffAppealsBeforeIndependentStaffAttorneyOrSupervisingAuditor : Bool
  advanceNoticeOfRecording : Bool
  recorded : Bool

def staffConference : Rule Conference (Bool × Bool × Bool × Bool) :=
  -- Reasonable time & convenient office, notify right before
  -- conference to have attorney/accountant/agent, recording
  -- permission, right to a copy of any recording.
  whenTrue (·.staffAppealsBeforeIndependentStaffAttorneyOrSupervisingAuditor)
    (fun c => (true,true,c.advanceNoticeOfRecording,c.recorded))

theorem tolling_not_abate (a : Stay) :
    (branch advocate a).tollLimitations = a.stayPending ∧
    (branch advocate a).changesAccruingInterestOrPenalty = false := ⟨rfl,rfl⟩

end TaxLaw.Procedure
