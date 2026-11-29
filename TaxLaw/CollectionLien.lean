import TaxLaw.TrustRestraint
namespace TaxLaw.Merchants
open SourceReading Procedure Lean
structure Suit where
  due : Date
  delinquent : Option Date
  activeAbstractOrNoticeLien : Bool
  suitDay : Date
def canSue (x : Suit) :=
  withinMonths x.due 36 x.suitDay || x.delinquent.any (fun d => withinMonths d 36 x.suitDay) ||
  x.activeAbstractOrNoticeLien
def stateAction : Article "CA:6711" :=
  ⟨direct canSue (fun _ => "May sue for collection in state's name in state, other state or federal court")⟩
def serveUse : Article "CA:6715" :=
  ⟨onFacts (fun ordinary_agentHere_registeredAtOnceToPrincipal : Bool × Bool × Bool =>
    ordinary_agentHere_registeredAtOnceToPrincipal.1 ||
      ordinary_agentHere_registeredAtOnceToPrincipal.2.1 && ordinary_agentHere_registeredAtOnceToPrincipal.2.2)⟩
structure Claim where
  unpaidDue : Date
  filingDay : Date
  principal : Nat
  interest : Nat
  penalty : Nat
  completeCertificateFiled : Bool
def combined (x : Claim) := x.principal+x.interest+x.penalty
def fileInCounty : Article "CA:6736" :=
  ⟨direct (fun x : Claim => withinMonths x.unpaidDue 120 x.filingDay)
      (fun x => (combined x,"May file with superior court clerk in any county. Specify amounts, person, record address, compliance and judgment request."))⟩
def clerkEnters : Article "CA:6737" :=
  ⟨direct Claim.completeCertificateFiled (fun x => (combined x,x.filingDay,"Immediate entry for People"))⟩
structure Abstract where
  judgment : Date
  initiallyRecorded : Date
  lastValidExtension : Option Date
  laterRecording : Option Date
  discharged : Bool
  ownedRealPropertyInRecordingCounty : Bool
def recordEnd (x : Abstract) :=
  let start := x.lastValidExtension.getD x.judgment
  months ((x.laterRecording.filter (withinMonths start 120)).getD start) 120
def realLien : Article "CA:6738" :=
  ⟨direct (fun x => x.ownedRealPropertyInRecordingCounty && !x.discharged &&
    withinMonths x.judgment 120 x.initiallyRecorded)
    (fun x => (x.initiallyRecorded,recordEnd x,"Effect and priority of judgment lien in recording county"))⟩
def execution : Article "CA:6739" :=
  ⟨direct (fun judgmentAndRequested : Bool × Bool => judgmentAndRequested.1 && judgmentAndRequested.2)
    (fun _ => "Execution shall issue as on other judgments with CCP sales")⟩
structure Release where
  sufficientlySecuredElsewhere : Bool
  collectionNotJeopardized : Bool
  unenforceableIncludingInterest : Bool
  certificate : Bool
def options (x : Release) :=
  let sub := x.sufficientlySecuredElsewhere || x.collectionNotJeopardized
  (sub || x.unenforceableIncludingInterest,sub,x.certificate)
def mayReleaseOrSubordinate : Article "CA:6740" := ⟨onFacts options⟩
structure Rank where
  insolvent : Bool
  voluntarilyAssigned : Bool
  insufficientEstate : Bool
  absentConcealedOrAbscondedAndLevy : Bool
  priorRecordedOrPerfected : Bool
  preferredPersonalServices1204or1206 : Bool
def preferred (q : Rank) :=
  (q.insolvent || q.voluntarilyAssigned || q.insufficientEstate || q.absentConcealedOrAbscondedAndLevy) &&
  !q.priorRecordedOrPerfected && !q.preferredPersonalServices1204or1206
def priority : Article "CA:6756" := ⟨onFacts preferred⟩
inductive LienDate where
  | disclosed (received delinquent : Date)
  | jeopardyMailedOrIssued (d : Date)
  | otherFinal (d : Date)
def starts : LienDate → Date
  | .disclosed r d => later r (some d)
  | .jeopardyMailedOrIssued d | .otherFinal d => d
structure Attachment where
  basis : LienDate
  unpaidWhenDueTotalIncludingCosts : Nat
  section362StayAtThatDate : Bool
def lienOn (x : Attachment) :=
  if x.section362StayAtThatDate || x.unpaidWhenDueTotalIncludingCosts == 0 then none
  else some (starts x.basis,x.unpaidWhenDueTotalIncludingCosts)
def statutory : Article "CA:6757" := ⟨onFacts lienOn⟩
theorem respects_bankruptcy (x : Attachment) (s : x.section362StayAtThatDate) :
    lienOn x = none := by simp [lienOn,s]
def warrant : Article "CA:6776" :=
  ⟨direct (fun q : CollectionDates × Date => q.1.defaultOrDebtWasDueOn.stamp ≤ q.2.stamp &&
     q.2.stamp ≤ (through q.1).stamp)
     (fun _ => "Board or authorized representative may issue to sheriff, marshal or CHP with writ effect")⟩
def expenses : Article "CA:6777" :=
  ⟨onFacts (fun comparableWritFeesCommissionsAndCosts : Nat =>
     (comparableWritFeesCommissionsAndCosts,"May pay or advance. Board approval of publication charges."))⟩
end TaxLaw.Merchants
