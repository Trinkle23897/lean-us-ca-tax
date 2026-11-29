import TaxLaw.ExemptKinds

namespace TaxLaw.TaxExempt
open SourceReading Lean

inductive FederalPaper where
  | missing | individual | coveredGroup (subordinateProof : Bool)
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Loss where
  | noLoss | fraud | diverted | delinquent | governance | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure Claim where
  organization : Entity
  formedAndRunForNonprofit : Bool
  complete3500AndPositiveDetermination : Bool
  deliveredToFTB : FederalPaper
  caOrQualifiedCorporation : Bool
  listedSuspendedOrForfeitedAtReceipt : Bool
  bothListsRestored : Bool
  subsequentFederalLoss : Loss
  noticeDelivered : Bool
  ftbExercisesDiscretion : Bool
  ftbSeparateRevocation : Bool
  allOtherExemptionTestsPassed : Bool
  deriving Repr, ToJson, FromJson

def byLetter (x : Claim) :=
  [3,4,5,6,7,19].contains (code x.organization) &&
    (x.deliveredToFTB == .individual || x.deliveredToFTB == .coveredGroup true)
def blocked (x : Claim) :=
  x.caOrQualifiedCorporation && x.listedSuspendedOrForfeitedAtReceipt && !x.bothListsRestored

def acknowledgment (x : Claim) :=
  x.formedAndRunForNonprofit && satisfies true x.organization && byLetter x && !blocked x
def independent (x : Claim) :=
  (x.formedAndRunForNonprofit || [2,25].contains (code x.organization)) &&
    satisfies true x.organization && x.complete3500AndPositiveDetermination

def retentionPermitted (amended : Bool) (x : Claim) :=
  amended && code x.organization == 3 && x.noticeDelivered &&
    x.subsequentFederalLoss == .other && acknowledgment x
def hasFederalCategory (x : Claim) :=
  (code x.organization ≤ 25 || code x.organization == 101) &&
    satisfies false x.organization && x.subsequentFederalLoss == .noLoss

structure Recognition where
  selectedFederalCategory : Bool
  stateByDetermination : Bool
  requiredInitialAcknowledgment : Bool
  federalLossNoticeOutstanding : Bool
  stateStatusAtEnd : Option Bool
  retentionPermitted : Bool
  deriving Repr, ToJson, DecidableEq

def recognize (amended : Bool) (x : Claim) : Recognition :=
  let ack := acknowledgment x
  let directRoute := independent x
  let lost := x.subsequentFederalLoss != .noLoss
  let wait := ack && lost && !x.noticeDelivered
  let discretion := retentionPermitted amended x
  let status := if x.ftbSeparateRevocation then some false
    else if wait then none
    else some (directRoute || (ack && (!lost || (discretion && x.ftbExercisesDiscretion))))
  ⟨hasFederalCategory x,directRoute,ack,wait,status,discretion⟩

def federalStatus : Article "US:501" := ⟨direct Claim.allOtherExemptionTestsPassed hasFederalCategory⟩
-- The frozen copy contains the AB 2084 amendment. Proofs about it do
-- not establish that this text controlled the 2025 computation.
def confirmation : Article "CA:23701" :=
  ⟨direct Claim.allOtherExemptionTestsPassed (recognize true)⟩

def for2025 (x : Claim) : Except String Recognition := do
  if !x.allOtherExemptionTestsPassed || x.ftbExercisesDiscretion ||
      (x.complete3500AndPositiveDetermination && byLetter x) then
    throw "Establish one route, authority dates, continued compliance, initial letter class and all other applicable tests. AB 2084 retention is outside 2025."
  return recognize false x

theorem version_limits (x : Claim) :
    (recognize false x).retentionPermitted = false := rfl

theorem eligible_loss (q : Claim) (h : retentionPermitted true q) :
    code q.organization = 3 ∧ q.subsequentFederalLoss = .other ∧ q.noticeDelivered := by
  simp [retentionPermitted] at h
  grind

theorem suspended_independent_of_irs (x : Claim) (h : blocked x) :
    !acknowledgment x := by simp [acknowledgment,h]

def letter (paper : FederalPaper) (inactive := false) (lost := Loss.noLoss) (sent := true) : Claim :=
  ⟨.charity true true false false false true,true,false,paper,true,inactive,false,lost,sent,
    false,false,true⟩

theorem revocation_scenario :
    (recognize false (letter (.coveredGroup false))).stateStatusAtEnd = some false ∧
    (recognize false (letter (.coveredGroup true))).stateStatusAtEnd = some true ∧
    (recognize false (letter .individual false .other false)).stateStatusAtEnd = none ∧
    (recognize false (letter .individual false .other)).stateStatusAtEnd = some false ∧
    (recognize true {letter .individual false .other with ftbExercisesDiscretion := true}).stateStatusAtEnd = some true := by decide +kernel

structure Bargain where
  vebaPlan : Bool
  employerLegalServicePlan23701q : Bool
  secretaryAcceptsCollectiveAndGoodFaith : Bool
  benefitsAndEligibilityPass : Bool
  compensationBaseWithinAdjustedCapOr79d : Bool
  vebaOrSupplementalTrust : Bool
  noticeGiven : Bool
  lateAndTestingEarlierPeriod : Bool
  copyWithStateTimely : Bool

def benefitTest (ca : Bool) (z : Bargain) :=
  !(z.vebaPlan || (ca && z.employerLegalServicePlan23701q)) ||
    z.secretaryAcceptsCollectiveAndGoodFaith ||
      (z.benefitsAndEligibilityPass && z.compensationBaseWithinAdjustedCapOr79d)
def noticeMet (z : Bargain) :=
  !z.vebaOrSupplementalTrust || (z.noticeGiven && !z.lateAndTestingEarlierPeriod)
def planQualification : Article "US:505" :=
  ⟨direct (fun _ => true) (fun z => benefitTest false z && noticeMet z)⟩
def vebaCopy : Article "CA:23705" :=
  ⟨direct (fun _ => true) (fun z => (benefitTest true z,!z.noticeGiven || z.copyWithStateTimely))⟩

structure Formation where
  civicOrg : Bool
  startDay : Nat
  secretaryExtraDaysReasonableCause : Nat
  received : Option Nat
  identityDateStatePurposeAndFee : Bool
  determinationRequested : Bool

def civicNotice (x : Formation) :=
  let last := x.startDay + 60 + x.secretaryExtraDaysReasonableCause
  (last,x.received.any (fun t => x.startDay ≤ t && t ≤ last && x.identityDateStatePurposeAndFee),
    x.received.map (·+60),x.determinationRequested)
def welfareNotice : Article "US:506" := ⟨direct Formation.civicOrg civicNotice⟩
def instrumentality : Article "CA:23706" :=
  ⟨direct (fun q : Bool × Nat => q.1 && q.2 ≥ 1985) (fun _ => "provide chapter 2 or 3 exemption in this Part")⟩
def playBingo : Article "CA:23710" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2) (fun _ => "lawful games with exclusively charitable proceeds do not disqualify")⟩

theorem negotiated_plan_still_needs_notice (x : Bargain)
    (h : x.secretaryAcceptsCollectiveAndGoodFaith) (a : x.vebaOrSupplementalTrust)
    (b : !x.noticeGiven) : benefitTest false x ∧ !noticeMet x := by
  simp_all [benefitTest,noticeMet]

end TaxLaw.TaxExempt
