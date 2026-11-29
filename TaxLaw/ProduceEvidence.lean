import TaxLaw.TaxRuling
namespace TaxLaw.TraderRights
open Lean SourceReading Procedure Merchants

inductive Information where
 | federalThirdPartySubpartBOrC61 | stateThirdParty18637to18647 | eddWagesAccessibleAsSpecified | other
 deriving Repr, FromJson, ToJson, DecidableEq
structure Disputed where
  forumUSCourt : Bool
  state19045or19324AppealSince1998 : Bool
  report : Information
  reasonableDispute : Bool
  fullyCooperatedWithReasonableRequests : Bool
  factualIssueRelevantSubtitleAorB : Bool
  credibleEvidenceIntroduced : Bool
  substantiatedAndRecordsMaintained : Bool
  partnershipCorporationTrust : Bool
  entityMeets7430SizeAndProceduralTests : Bool
  qualifiedTrust645YearEndStrictlyBetweenDeathAndApplicableDate : Bool
  otherSpecificCodeBurden : Bool
  individual : Bool
  incomeSolelyReconstructedByUnrelatedStatistics : Bool
  penaltyAdditionOrAdditionalAmount : Bool
  deriving Repr, FromJson, ToJson
def corroborate (x : Disputed) :=
  x.reasonableDispute && x.fullyCooperatedWithReasonableRequests &&
    if x.forumUSCourt then x.report == .federalThirdPartySubpartBOrC61 else
      x.state19045or19324AppealSince1998 &&
      (x.report == .stateThirdParty18637to18647 || x.report == .eddWagesAccessibleAsSpecified)
def shiftProof (x : Disputed) :=
  x.factualIssueRelevantSubtitleAorB && !x.otherSpecificCodeBurden && x.credibleEvidenceIntroduced &&
  x.substantiatedAndRecordsMaintained && x.fullyCooperatedWithReasonableRequests &&
    (!x.partnershipCorporationTrust || x.entityMeets7430SizeAndProceduralTests ||
     x.qualifiedTrust645YearEndStrictlyBetweenDeathAndApplicableDate)
structure Burden where
  mustProduceAdditionalProbativeInformation : Bool
  federalProofCredibleEvidence : Bool
  federalProofStatisticalReconstruction : Bool
  federalProductionForIndividualPenalty : Bool
  deriving ToJson, Repr, DecidableEq
def whoBears (q : Disputed) : Burden :=
  ⟨corroborate q,q.forumUSCourt && shiftProof q,
    q.forumUSCourt && q.individual && q.incomeSolelyReconstructedByUnrelatedStatistics,
    q.forumUSCourt && q.individual && q.penaltyAdditionOrAdditionalAmount⟩
def independentProof : Article "US:7491" := ⟨direct Disputed.forumUSCourt whoBears⟩
def reports : Article "US:6201" := ⟨direct Disputed.forumUSCourt corroborate⟩
def appealDocuments : Article "CA:21024" :=
  ⟨direct (fun q => !q.forumUSCourt && q.state19045or19324AppealSince1998) corroborate⟩
theorem individual_penalty (q : Disputed) (i : q.individual) (c : q.forumUSCourt)
    (p : q.penaltyAdditionOrAdditionalAmount) (s : q.otherSpecificCodeBurden) :
    (whoBears q).federalProductionForIndividualPenalty ∧ (whoBears q).federalProofCredibleEvidence = false := by
  simp [whoBears,shiftProof,i,c,p,s]
def examination (q : Disputed) : Except String Burden := do
  if q.forumUSCourt == q.state19045or19324AppealSince1998 || (q.individual && q.partnershipCorporationTrust) then
    throw "Select one qualified forum and taxpayer type"
  return whoBears q
def discrepancies (ca cooperate : Bool) : Disputed :=
  ⟨!ca,ca,if ca then .eddWagesAccessibleAsSpecified else .federalThirdPartySubpartBOrC61,
   true,cooperate,true,false,true,false,false,false,false,true,false,true⟩
def credible : Disputed := {discrepancies false true with credibleEvidenceIntroduced := true}
end TaxLaw.TraderRights
