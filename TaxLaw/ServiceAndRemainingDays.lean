import TaxLaw.IncomeAndTransferCalendars
import TaxLaw.DelayedReturns
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Returns (Service)

inductive Act7508 where
 | fileTaxReturn | payment | courtPetitionOrAppeal | allowCreditOrRefund
 | claimRefund | sueForRefund | assessment | noticeOrDemand | collect
 | governmentSuit | otherActSpecified
 | creditOrRefundAmount | certify7345 | overpaymentInterestAmount | outsideSection
 deriving DecidableEq, Repr, ToJson, FromJson

def timeActs : List Act7508 :=
  [.fileTaxReturn,.payment,.courtPetitionOrAppeal,.allowCreditOrRefund,.claimRefund,.sueForRefund,
   .assessment,.noticeOrDemand,.collect,.governmentSuit,.otherActSpecified]

def disasterAct (a : Act7508) := (timeActs.take 6).contains a

inductive QualifyingService where
 | designated112AreaDuringPresidentialPeriod
 | contingency101a13DuringOperation (deployedAbroadAwayFromStation : Bool)
 | desertShield (inDesignatedArea : Bool) (firstCombatDesignation : Date)
 | other
 deriving Repr, ToJson, FromJson

structure ServiceFacts where
  forcesOrSupport : Bool
  deployment : QualifyingService
  first : Date
  last : Date
  throughMissingUnder6013f3 : Option Date
  spouse : Bool
  yearStart : Date
  vietnam : Bool
  termination112 : Option Date
  injuryDuringService : Bool
  /-- One continuous episode. Mixed-location or interrupted episodes
      require separate findings. -/
  hospitalization : Option (Date × Date)
  insideUS : Bool
  deriving Repr, ToJson, FromJson

def deploymentCovered (s : ServiceFacts) :=
    s.forcesOrSupport && s.first.valid && s.last.valid && s.first.stamp≤s.last.stamp &&
    match s.deployment with
    | .designated112AreaDuringPresidentialPeriod => true
    | .contingency101a13DuringOperation stationed => stationed
    | .desertShield area first => area && first.valid && 19900802≤s.first.stamp && s.last.stamp≤first.stamp
    | .other => false

def missingEnds (s : ServiceFacts) :=
   s.throughMissingUnder6013f3.filter (fun d => d.valid && d.stamp≥s.last.stamp)

def hospitalDays (s : ServiceFacts) :=
   s.hospitalization.filter (fun (a,b) => s.injuryDuringService && a.valid && b.valid &&
       s.first.stamp≤a.stamp && a.stamp≤b.stamp)

structure CombatAct where
  service : ServiceFacts
  act : Act7508
  ordinaryWindow : Date × Date
  closedDays : List Date
  timelyReturnAfterRelief : Bool
  collection6502Measurement : Bool
  action6851Ch70or71OrRelated : Bool
  agencyFindsCollectionInJeopardy : Bool
  govAssessmentCollectionOrConnectedAction : Bool
  previouslyAscertainedEntitlement : Bool
  mailNotAcceptedOnSigningDueToCombatByPostalOrder : Bool
  requiredNoticePreparedAndSigned : Option Date
  deriving Repr, ToJson, FromJson

def governmentException (c : CombatAct) :=
  c.action6851Ch70or71OrRelated || (c.act == .collect && c.agencyFindsCollectionInJeopardy)

def agencyUnknown (x : CombatAct) :=
  x.govAssessmentCollectionOrConnectedAction && !x.previouslyAscertainedEntitlement

def operation (x : CombatAct) : Service :=
   let s := x.service
   let stay := hospitalDays s
   ⟨deploymentCovered s,s.spouse,s.termination112.any (fun d =>
     s.yearStart.stamp>(Procedure.months d 24).stamp),s.vietnam,x.act != .outsideSection,
    x.act == .overpaymentInterestAmount,governmentException x || agencyUnknown x,
    x.collection6502Measurement,s.first,(missingEnds s).getD s.last,
    stay.map Prod.snd,s.insideUS,(stay.map Prod.fst).getD s.last⟩

def suspends (q : CombatAct) :=
    Returns.coveredCombat (operation q) && !governmentException q && !agencyUnknown q

def reliefInterval (q : CombatAct) :=
   (q.service.first,California.Statute.plusDays 180 (Returns.lastCombat (operation q)))

-- The 180th day is the end of the disregarded period. Add unused
-- filing days, counting the original last day. Do not revive an expired
-- filing period. Single covered interval and a known original window.
def daysLeft (original : Date × Date) (onEntry : Date) :=
   civilDay original.2 + 1 - max (civilDay original.1) (civilDay onEntry)

def postponedAct (x : CombatAct) : Option Date := do
   let (a,b) := x.ordinaryWindow
   if !a.valid || !b.valid || b.stamp<a.stamp || !(timeActs.contains x.act) then none
   else
     let (entry,through) := reliefInterval x
     let overlapping := entry.stamp≤b.stamp && through.stamp≥a.stamp
     let last := if suspends x && overlapping then
        California.Statute.plusDays (daysLeft (a,b) entry) through else b
     Returns.following last x.closedDays

theorem expired_not_reopened (q : CombatAct) (entry : q.ordinaryWindow.2.stamp<q.service.first.stamp)
    (begins : q.ordinaryWindow.1.valid) (ends : q.ordinaryWindow.2.valid)
    (order : q.ordinaryWindow.1.stamp≤q.ordinaryWindow.2.stamp) (timed : timeActs.contains q.act) :
    postponedAct q=Returns.following q.ordinaryWindow.2 q.closedDays := by
  have a : ¬q.ordinaryWindow.2.stamp<q.ordinaryWindow.1.stamp := by omega
  have b : ¬q.service.first.stamp≤q.ordinaryWindow.2.stamp := by omega
  simp only [postponedAct,reliefInterval,timed,begins,ends]
  simp [a,b]

theorem spouse_hospital_end (c : CombatAct) (s : c.service.spouse) (h : c.service.insideUS) :
   Returns.lastCombat (operation c)=(missingEnds c.service).getD c.service.last :=
  Returns.spouse_domestic_hospital (operation c) s h

def injuredFiler (spouse : Bool) : CombatAct :=
  let s : ServiceFacts :=
     ⟨true,.designated112AreaDuringPresidentialPeriod,⟨2025,11,21⟩,⟨2026,2,27⟩,
       none,spouse,⟨2025,1,1⟩,false,none,true,some (⟨2026,2,28⟩,⟨2026,3,2⟩),true⟩
  ⟨s,.fileTaxReturn,(⟨2026,1,1⟩,⟨2026,4,15⟩),[],true,false,false,false,false,true,false,none⟩

set_option maxRecDepth 20000 in
theorem inpatient_and_spouse :
    daysLeft (injuredFiler true).ordinaryWindow (injuredFiler true).service.first = 105 ∧
    postponedAct (injuredFiler true) = some ⟨2026,12,9⟩ ∧
    postponedAct (injuredFiler false) = some ⟨2026,12,14⟩ := by decide +kernel
end TaxLaw.CodeConstructionLaw
