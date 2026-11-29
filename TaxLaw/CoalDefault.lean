import TaxLaw.CoalBenefits
namespace TaxLaw.AgencyFunds
open SourceReading Procedure Merchants Lean
/-- Consecutive calendar days. The common due date has index zero. One
    identical failure per beneficiary. Only a continuous recognized ignorance
    period from index zero is represented. -/
structure CoalDelay where
  identicalFailures : Nat
  dueToPaidDayDifference : Nat
  firstKnowledgeOrConstructiveKnowledgeFromDue : Nat
  approvedIgnorancePeriodDays : Nat
  dueToReasonableCause : Bool
  willfulNeglect : Bool
  discretionaryWaiverGrantedDollars : Nat
  legalDatesBeneficiaryCountAndAllDeterminationsConfirmed : Bool
  deriving Repr,ToJson,FromJson
def activeFailure (q : CoalDelay) : Bool := q.identicalFailures>0 && q.dueToPaidDayDifference>0
def canWaive (q : CoalDelay) := q.dueToReasonableCause && !q.willfulNeglect
def cured (q : CoalDelay) := canWaive q &&
    q.firstKnowledgeOrConstructiveKnowledgeFromDue ≤ q.dueToPaidDayDifference &&
    q.dueToPaidDayDifference < q.firstKnowledgeOrConstructiveKnowledgeFromDue+30
def fullCharge (q : CoalDelay) :=
  100 * q.identicalFailures * (q.dueToPaidDayDifference+1-q.approvedIgnorancePeriodDays)
def gross (q : CoalDelay) := if activeFailure q && !cured q then fullCharge q else 0
def net (q : CoalDelay) :=
  gross q - (if canWaive q then q.discretionaryWaiverGrantedDollars else 0)
theorem cure_relieves_all (q : CoalDelay) (h : cured q) : net q=0 := by simp [net,gross,h]
theorem no_grace_on_neglect (q : CoalDelay) (h : q.willfulNeglect) (a : activeFailure q) :
  net q=fullCharge q := by simp [net,gross,cured,canWaive,h,a]
def dailyPenalty : Article "US:9707" :=
 ⟨checked activeFailure cured net (fun _ => 0) net (by
   intro x _
   split
   · exact cure_relieves_all x (by assumption)
   · rfl)⟩
structure CoalInvoice where
  knowledgeDayInclusive : Nat
  timelyReasonableCorrection : Bool
  beforeDiscretionaryWaiver : Nat
  liableLike4980B : Nat
  deriving Repr,DecidableEq,ToJson
def penalty (x : CoalDelay) : Except String CoalInvoice :=
 if !x.legalDatesBeneficiaryCountAndAllDeterminationsConfirmed ||
    x.firstKnowledgeOrConstructiveKnowledgeFromDue>x.dueToPaidDayDifference ||
    x.approvedIgnorancePeriodDays>x.firstKnowledgeOrConstructiveKnowledgeFromDue ||
    (x.discretionaryWaiverGrantedDollars>0 && (!canWaive x || gross x < x.discretionaryWaiverGrantedDollars))
 then .error "Establish premium obligation, first responsible person's knowledge, periods and actual waiver."
 else .ok ⟨x.dueToPaidDayDifference+1-x.firstKnowledgeOrConstructiveKnowledgeFromDue,
      activeFailure x && cured x,gross x,net x⟩
def missed (day : Nat) (neglect : Bool) : CoalDelay :=
 ⟨2,8+day,9,9,true,neglect,0,true⟩
structure PlanCheck where
  beneficiary : Beneficiary
  eligibilityFamilyStatusAndSurvivingObligationsConfirmed : Bool
  deriving Repr,ToJson,FromJson
structure PlanAnswer where
  combinedHealth : Bool
  combinedDeath : Bool
  employerDuty : Bool
  alternative1992 : Bool
  deriving Repr,DecidableEq,ToJson
def classifyPlan (p : PlanCheck) : Except String PlanAnswer :=
 let q := p.beneficiary
 if !p.eligibilityFamilyStatusAndSurvivingObligationsConfirmed || !q.retirementDate.valid ||
    (combined q && q.retirementDate.stamp>19920720) ||
    (q.inEmployerPlanFeb1_1993 && q.retirementDate.stamp>19930201) then
   .error "Confirm historical status, cutoff dates, signatories, continued eligibility and actual coverage."
 else .ok ⟨combined q,death q,employer q,plan1992 q⟩
def retire (m d : Nat) : PlanCheck :=
 ⟨⟨false,false,false,true,true,false,false,⟨1994,m,d⟩⟩,true⟩
end TaxLaw.AgencyFunds
