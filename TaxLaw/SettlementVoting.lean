import TaxLaw.SettlementThresholds
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive DisputeStage where
  | protest | appeal | refundClaim | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive SettlementActor where
  | director | chiefCounsel | executive | executiveAndCounsel | boardItself | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ConfidentialSubject where
  | tradeSecret | patent | process | styleOfWork | apparatus | businessSecret
  | organization | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure Disclosure where
  subject : ConfidentialSubject
  adverseToPerson : Bool
  adverseToNationalDefense : Bool
  deriving Repr, ToJson, FromJson
def removeFromRecord (d : Disclosure) :=
  d.subject != .other && (d.adverseToPerson || d.adverseToNationalDefense)

structure SettlementAmounts where
  principal : Nat
  penalty : Nat
  interest : Nat
  deriving Repr, ToJson, FromJson
def SettlementAmounts.sum (s : SettlementAmounts) := s.principal + s.penalty + s.interest
structure Recommendation where
  recommendedBy : SettlementActor
  chiefCounselAuthorized : Bool
  attorneyGeneralReceived : Option Date
  attorneyGeneralWrittenConclusionSent : Option Date
  attachedToRecommendation : Bool
  submittedForApproval : Option Date
  deriving Repr, ToJson, FromJson
structure RecordedVote where
  actor : SettlementActor
  day : Date
  vote : TraderRights.Vote
  rejectionVotes : Nat
  membership : Nat
  deriving Repr, ToJson, FromJson
def voteByMajority (action : RecordedVote) :=
  action.rejectionVotes ≤ action.membership && 2*action.rejectionVotes > action.membership

inductive NegotiationEvidence where
  | offer | conduct | statement | unrelated
  deriving Repr, DecidableEq, ToJson, FromJson
structure DisputedSettlement where
  civilDisputeUnderPart : Bool
  healthSafetyFeeUnder : String
  stage : DisputeStage
  negotiationBegan : Date
  asOf : Date
  disputed : SettlementAmounts
  proposed : SettlementAmounts
  smallSettlementRoute : Bool
  indexes : PriceHistory
  recommendation : Recommendation
  decision : Option RecordedVote
  agreementEnteredOn : Option Date
  disclosure : Disclosure
  fraudShown : Bool
  materialFactMisrepresented : Bool
  inAdjudicationOrCivilAction : Bool
  evidence : NegotiationEvidence
  offeredToProveChargeLiability : Bool
  withinEvidenceCode1152Exception : Bool
  deriving Repr, ToJson, FromJson
def disputedReduction (q : DisputedSettlement) :=
  (q.disputed.principal-q.proposed.principal) + (q.disputed.penalty-q.proposed.penalty)
def fitsVersion (src : String) (d : Date) :=
  d.valid && match settlementAgency src with
     | .department => d.stamp ≥ 20240101
     | .boardOfEqualization => d.stamp ≥ 20070101
     | .franchise => d.stamp ≥ 20030101
def disputeInScope (src : String) (q : DisputedSettlement) :=
  q.civilDisputeUnderPart && q.stage != .other && q.negotiationBegan.valid && q.asOf.valid &&
    q.negotiationBegan.stamp ≤ q.asOf.stamp &&
    (src != "43522" || ["105190","105310"].contains q.healthSafetyFeeUnder)
def authorizedToRecommend (office : SettlementOffice) (r : Recommendation) :=
  if office == .department then r.recommendedBy == .chiefCounsel else
   r.recommendedBy == .executive || (r.recommendedBy == .chiefCounsel && r.chiefCounselAuthorized)
def advisoryDue (r : Recommendation) :=
  (r.attorneyGeneralReceived.filter Date.valid).map (California.Statute.plusDays 30)
def approvedSubmission (office : SettlementOffice) (q : DisputedSettlement) : Option Date := do
  let r := q.recommendation
  let sent ← r.submittedForApproval
  guard (sent.valid && q.negotiationBegan.stamp ≤ sent.stamp && sent.stamp ≤ q.asOf.stamp)
  if q.smallSettlementRoute then
    guard (office == .department)
  else
    let received ← r.attorneyGeneralReceived
    let written ← r.attorneyGeneralWrittenConclusionSent
    guard (authorizedToRecommend office r && received.valid && written.valid &&
       received.stamp ≤ written.stamp && written.stamp ≤ sent.stamp && r.attachedToRecommendation)
  return sent
def authorizedSettlementVote (office : SettlementOffice) (small : Bool) (vote : RecordedVote) :=
  if office == .department then vote.actor == .director
  else if small then vote.actor == .executiveAndCounsel
  else vote.actor == .boardItself && (vote.vote != .reject || voteByMajority vote)
def decisionInPeriod (office : SettlementOffice) (q : DisputedSettlement) : Option RecordedVote := do
  let v ← q.decision
  guard (authorizedSettlementVote office q.smallSettlementRoute v && v.day.valid &&
    q.negotiationBegan.stamp ≤ v.day.stamp && v.day.stamp ≤ q.asOf.stamp)
  if let some start := approvedSubmission office q then
    guard (Procedure.withinDays (civilDay start) 45 (civilDay v.day))
  return v
def settlementDay (office : SettlementOffice) (q : DisputedSettlement) :=
  let explicit := (decisionInPeriod office q).map (·.day)
  let automatic := (approvedSubmission office q).map (California.Statute.plusDays 45)
  explicit.getD (Procedure.earlier q.asOf automatic)
def belowSettlementThreshold (office : SettlementOffice) (q : DisputedSettlement) :=
  disputedReduction q > 0 &&
    (limitAtSettlement office (settlementDay office q) q.indexes).any (fun t =>
       disputedReduction q ≤ 100*t.dollars)
def settlementVoteResult (src : String) (q : DisputedSettlement) : TraderRights.Action :=
  let office := settlementAgency src
  let vote := (decisionInPeriod office q).map (·.vote)
  let submission := approvedSubmission office q
  let age := submission.map (fun day => civilDay q.asOf - civilDay day)
  let properRoute := if q.smallSettlementRoute then
    belowSettlementThreshold office q &&
       (office != .department || q.recommendation.submittedForApproval.isNone || submission.isSome)
    else submission.isSome
  let ready := properRoute && disputeInScope src q && fitsVersion src (settlementDay office q)
  TraderRights.action ready age vote
def settledAgreement (src : String) (q : DisputedSettlement) :=
  TraderRights.granted (settlementVoteResult src q) && q.agreementEnteredOn.any (fun date =>
      date.valid && q.negotiationBegan.stamp ≤ date.stamp && date.stamp ≤ q.asOf.stamp)
def settlementPublication (src : String) (q : DisputedSettlement) :=
  TraderRights.granted (settlementVoteResult src q) && disputedReduction q > 50000
def excludedFromProof (q : DisputedSettlement) :=
  q.negotiationBegan.valid && q.negotiationBegan.stamp ≥ 20071005 && q.inAdjudicationOrCivilAction &&
    (q.evidence == .offer || ((q.evidence == .conduct || q.evidence == .statement) &&
     q.offeredToProveChargeLiability && !q.withinEvidenceCode1152Exception))
def disputeExample : DisputedSettlement :=
  ⟨true,"105190",.refundClaim,⟨2025,1,3⟩,⟨2025,3,20⟩,⟨2200000,100000,1000⟩,⟨800000,0,0⟩,false,⟨[],[]⟩,
   ⟨.chiefCounsel,true,some ⟨2025,1,5⟩,some ⟨2025,1,30⟩,true,some ⟨2025,2,1⟩⟩,
   none,some ⟨2025,3,19⟩,⟨.process,true,false⟩,false,false,true,.statement,true,false⟩
def smallDispute (reduction : Nat) : DisputedSettlement :=
  {disputeExample with
    smallSettlementRoute := true
    disputed := ⟨reduction,0,100000⟩,proposed := ⟨0,0,0⟩
    decision := some ⟨.director,⟨2025,2,6⟩,.approve,0,0⟩}
theorem respective_threshold_and_publication :
    settlementVoteResult "7093.5" (smallDispute 1150000) = .approved ∧
    settlementVoteResult "7093.5" (smallDispute 1150001) = .ineligible ∧
    !settlementPublication "7093.5" (smallDispute 50000) ∧
    settlementPublication "7093.5" (smallDispute 50001) ∧
    !belowSettlementThreshold .boardOfEqualization (smallDispute 500001) := by decide +kernel
theorem settlement_vote_or_silence :
    let q := disputeExample
    settlementVoteResult "19442" {q with asOf := ⟨2025,3,18⟩} = .pending ∧
    settlementVoteResult "19442" q = .deemed ∧
    settlementVoteResult "19442" {q with decision := some ⟨.boardItself,⟨2025,3,18⟩,.reject,2,3⟩} = .rejected ∧
    settlementVoteResult "19442" {q with decision := some ⟨.boardItself,⟨2025,3,18⟩,.reject,1,3⟩} = .deemed ∧
    settlementVoteResult "19442" {q with recommendation := {q.recommendation with attachedToRecommendation := false}} = .ineligible ∧
    settlementVoteResult "19442" {q with stage := .other} = .ineligible ∧
    settledAgreement "32471" q := by decide +kernel
theorem evidence_and_harm :
    let q := disputeExample
    excludedFromProof q ∧ !excludedFromProof {q with withinEvidenceCode1152Exception := true} ∧
    excludedFromProof {q with evidence := .offer,offeredToProveChargeLiability := false} ∧
    removeFromRecord q.disclosure ∧ !removeFromRecord {q.disclosure with adverseToPerson := false} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
