import TaxLaw.EdgeExaminations
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Production Remedies formal timelyChallenge timelyDocuments remedies documentExcuse)
open California.Enterprise (Factor)

/-- §25112(b). Each constructor denotes an item meeting the indicated
    subject-matter description, before the demand and retention tests. -/
inductive EdgeDocument where
   | sourceAuditIncludingQuestionnaires
   | knowledgeableWithAccessToPricingOrCenters
   | taxAssignmentCorrespondenceOrForeignLiability (ordinarilyAvailable translated : Bool)
   | filedFederal6038SeriesOr6041
   | domesticEquivalent (createdDomestically : Bool) (votes : Factor)
   | stateReturnIncludingDC (included : Bool)
   | netIncomeFactorsOrGeography (needed reasonableRequest : Bool)
   | unrelated
   deriving Repr,ToJson,FromJson

inductive Duty where
   | disclose | discloseWithTranslation | identifyWithTitlesAndAddresses | prepareEquivalent
   deriving Repr,DecidableEq,ToJson

def requestKind : EdgeDocument → Option Duty
  | .unrelated => none
  | .taxAssignmentCorrespondenceOrForeignLiability usual translation =>
    if usual then some (if translation then .discloseWithTranslation else .disclose) else none
  | .knowledgeableWithAccessToPricingOrCenters => some .identifyWithTitlesAndAddresses
  | .domesticEquivalent home share =>
    if home && 2*share.here≥share.total then some .prepareEquivalent else none
  | .stateReturnIncludingDC true | .netIncomeFactorsOrGeography true true |
     .filedFederal6038SeriesOr6041 | .sourceAuditIncludingQuestionnaires => some .disclose
  | _ => none

def validDocument : EdgeDocument → Bool
  | .domesticEquivalent _ q => Multistate.validShare q
  | _ => true

structure RecordDuty where
   elected : Bool
   adjustmentPossible : Bool
   appealOrLitigationPending : Bool
   sought : Bool
   item : EdgeDocument
   deriving Repr,ToJson,FromJson

def booksDuty (x : RecordDuty) : Option (Bool × Option Duty) :=
    if !validDocument x.item then none else
    let d := requestKind x.item
    some (x.elected && d.isSome && (x.adjustmentPossible || x.appealOrLitigationPending),
          if x.elected && x.sought then d else none)

theorem retention_and_production (x : RecordDuty) (v : Bool × Option Duty) :
   booksDuty x=some v ↔ validDocument x.item ∧
      (v.1 ↔ x.elected ∧ requestKind x.item≠none ∧
              (x.adjustmentPossible ∨ x.appealOrLitigationPending)) ∧
      v.2=(if x.elected ∧ x.sought then requestKind x.item else none) := by
    rcases v with ⟨a,b⟩
    simp [booksDuty];rw [Bool.eq_iff_iff (b:=a)]
    cases requestKind x.item <;> simp <;> grind

theorem exactly_half_suffices (x : Factor) :
   requestKind (.domesticEquivalent true x)=some .prepareEquivalent ↔ x.total≤2*x.here := by
   simp [requestKind]

def courtCounties : List String := ["Los Angeles","Sacramento","San Diego","San Francisco"]

theorem request_dates (x : Production) (v : Remedies) :
    some (remedies x)=some v ↔
      v.penalty=(if x.underElection ∧ x.failureForYear ∧ ¬x.reasonableCause
        then 1000+min 24000 (1000*((x.netContinuingDaysAfterFailureNotice-90+29)/30)) else 0) ∧
      (v.courtMayExclude ↔ x.underElection ∧ formal x ∧ 90≤x.daySinceMailingRequest ∧
        (∀ day,x.substantialComplianceDay=some day → 90≤day) ∧
        (¬x.reasonableCause ∨ (x.onlyForeignPenaltyBasis ∧ ¬x.inCameraAccepted)) ∧
        x.civilIssueOnFTBMotion) ∧
      (v.mayChallenge ↔ x.underElection ∧ formal x ∧ x.daySinceMailingRequest≤90) ∧
      (v.suspendsPenaltyClock ↔ x.underElection ∧ x.proceedingPending) ∧
      (v.suspendsLimitationClock ↔ x.underElection ∧ (x.proceedingPending ∨ x.appealPending)) := by
   rcases v with ⟨p,a,b,c,d⟩
   cases e : x.underElection
   · simp [remedies,e];grind
   · simp [remedies,e,Multistate.failedYear]
     rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b),Bool.eq_iff_iff (b:=d)]
     cases x.substantialComplianceDay <;> simp [documentExcuse,timelyDocuments,timelyChallenge,and_assoc] <;> grind

def quashRules (x : Production × String × Bool) :=
    let canBegin := (remedies x.1).mayChallenge && courtCounties.contains x.2.1
    (canBegin,x.1.proceedingPending,x.2.2)

theorem venue_compulsion_and_denial (x : Production × String × Bool) (v : Bool × Bool × Bool) :
    some (quashRules x)=some v ↔ (v.1 ↔ (remedies x.1).mayChallenge ∧ x.2.1∈courtCounties) ∧
     v.2.1=x.1.proceedingPending ∧ v.2.2=x.2.2 := by
   rcases v with ⟨a,b,c⟩
   simp only [quashRules,Option.some.injEq,Prod.mk.injEq]
   rw [Bool.eq_iff_iff (b:=a)]
   simp;grind
end TaxLaw.CompanyGroupLaw
