import TaxLaw.JointReturns

namespace TaxLaw.Returns
open Lean SourceReading California

/-! §§6015,18533. Amounts for an identified portion of a deficiency.
    Ignore community-property assignment. Findings of knowledge, duress,
    fraud, inequity, finality and facts in common must be established
    outside the code. Eligibility is distinct from an agency grant. -/

structure LiabilityShare where
  apportionedDeficiency : Nat
  netItemsMine : Nat
  netItemsBoth : Nat
  mySpecificTaxesAndDisallowedCredits : Nat
  allocatedAfterBenefitAndChildRules : Bool

-- Exact numerator and denominator. No benefit is inferred when the
-- reference base is missing. §(d)(2) items do not enter either ratio.
def portion (s : LiabilityShare) : Option (Nat × Nat) :=
  if !s.allocatedAfterBenefitAndChildRules || s.netItemsMine > s.netItemsBoth then none
  else if s.apportionedDeficiency == 0 then some (s.mySpecificTaxesAndDisallowedCredits,1)
  else if s.netItemsBoth == 0 then none
  else some (s.apportionedDeficiency*s.netItemsMine + s.mySpecificTaxesAndDisallowedCredits*s.netItemsBoth,
    s.netItemsBoth)

structure Asset where
  transferredByOther : Bool
  afterOneYearBeforeFirstReviewLetterOrCAProposedAssessment : Bool
  decreeOrWrittenInstrument : Bool
  principalAvoidanceEstablished : Option Bool
  value : Nat

def disqualified (x : Asset) :=
  x.transferredByOther && x.principalAvoidanceEstablished.getD
    (x.afterOneYearBeforeFirstReviewLetterOrCAProposedAssessment && !x.decreeOrWrittenInstrument)

structure Claim where
  filedJoint : Bool
  otherPartyErroneousUnderstatement : Nat
  noKnowledgeOrReasonPortion : Nat
  inequitable : Bool
  electedB : Bool
  electedC : Bool
  election : Date
  firstCollectionAgainstApplicant : Option Date
  assertedByElection : Bool
  noLongerMarriedOrLegallySeparated : Bool
  differentHouseholdsAllPrior12Months : Bool
  agencyProvedFraudulentScheme : Bool
  agencyProvedActualKnowledgeOfOtherItem : Bool
  provedDuress : Bool
  creditsOrRefundsOtherwisePermitted : Bool
  priorDecisionConclusive : Bool
  courtChangedUnder19006b : Bool
  equitableRequestTimelyAndBothOtherRoutesUnavailableForPortion : Bool

def precluded (ca : Bool) (x : Claim) :=
  !x.filedJoint || x.priorDecisionConclusive || (ca && x.courtChangedUnder19006b)

def timely (x : Claim) :=
  !x.firstCollectionAgainstApplicant.any
    (fun d => decide (x.election.stamp > (Procedure.months d 24).stamp))

def limitC (ca : Bool) (x : Claim) :=
  !precluded ca x && x.electedC && timely x && (ca || x.assertedByElection) &&
  (x.noLongerMarriedOrLegallySeparated || x.differentHouseholdsAllPrior12Months) &&
  !x.agencyProvedFraudulentScheme &&
  (!x.agencyProvedActualKnowledgeOfOtherItem || x.provedDuress)

structure Remedy where
  mandatoryBPlusAttributableAmounts : Nat
  capC : Option (Nat × Nat)
  equitableFDiscretionPossible : Bool
  creditRefundBFSubjectToGrant : Bool
  creditRefundFromC : Bool

def relief (ca : Bool) (x : Claim) (s : LiabilityShare) (received : List Asset) : Remedy :=
  let b := if !precluded ca x && x.electedB && timely x && x.inequitable then
    min x.otherPartyErroneousUnderstatement x.noKnowledgeOrReasonPortion else 0
  let add := ((received.filter disqualified).map Asset.value).sum
  let c := if limitC ca x then (portion s).map (fun (n,d) => (n+add*d,d)) else none
  let f := !precluded ca x && x.inequitable &&
    x.equitableRequestTimelyAndBothOtherRoutesUnavailableForPortion
  ⟨b,c,f,(b > 0 || f) && x.creditsOrRefundsOtherwisePermitted,false⟩

theorem no_limit_for_known (ca : Bool) (x : Claim) (s : LiabilityShare) (a : List Asset)
    (knows : x.agencyProvedActualKnowledgeOfOtherItem) (noDuress : x.provedDuress = false) :
    (relief ca x s a).capC = none := by simp [relief,limitC,knows,noDuress]

theorem no_refund_from_c (ca : Bool) (x : Claim) (s : LiabilityShare) (a : List Asset) :
    (relief ca x s a).creditRefundFromC = false ∧
    (relief ca x s a).mandatoryBPlusAttributableAmounts ≤ x.noKnowledgeOrReasonPortion := by
  simp [relief]; split <;> omega

-- §18533(i)–(k). A timely enumerated objection removes this
-- eligibility route. It does not dispose of the independent CA claim.
inductive OtherEvidence where
  | differentFacts | noOrChangedGrant | noParticipationOpportunity | unrelated | absent
  deriving DecidableEq, Repr, FromJson, ToJson

structure FederalRequest where
  stateJointReturn : Bool
  stateRequest : Bool
  sameFactsAndLiabilities : Bool
  grantedFederal6015 : Bool
  furnishedDetermination : Bool
  issuesAndLiabilitiesClear : Bool
  otherEvidence : OtherEvidence
  objectionBefore30DayExpiry : Bool
  sameFederalRequestProvedBeforeCADecision : Bool
  federalActionFinal : Bool
  dissolutionRevision19006b : Bool
  deriving Repr, ToJson, FromJson

structure Link where
  cannotGrantUnder18533 : Bool
  mayNotDenyYet : Bool
  federalEligibilityRoute : Bool
  mayRequestSupport : Bool
  enumeratedObjection : Bool
  deriving DecidableEq, Repr, ToJson

def obstruction (x : FederalRequest) :=
  x.objectionBefore30DayExpiry && x.otherEvidence != .absent && x.otherEvidence != .unrelated

def links (x : FederalRequest) : Link :=
  let claim := x.stateJointReturn && x.stateRequest && x.sameFactsAndLiabilities
  let route := claim && !x.dissolutionRevision19006b && x.grantedFederal6015 &&
    x.furnishedDetermination && !obstruction x
  ⟨x.dissolutionRevision19006b,claim && x.sameFederalRequestProvedBeforeCADecision &&
    !x.federalActionFinal,route,route && !x.issuesAndLiabilitiesClear,obstruction x⟩

theorem federal_not_automatic (x : FederalRequest) (r : (links x).federalEligibilityRoute) :
    x.stateRequest = true ∧ x.sameFactsAndLiabilities = true ∧ x.furnishedDetermination = true ∧
    obstruction x = false ∧ x.dissolutionRevision19006b = false := by
  simp [links] at r; grind

theorem pending_holds_denial (x : FederalRequest) :
    (links x).mayNotDenyYet = true ↔ x.stateJointReturn = true ∧ x.stateRequest = true ∧
    x.sameFactsAndLiabilities = true ∧ x.sameFederalRequestProvedBeforeCADecision = true ∧
    x.federalActionFinal = false := by simp [links, and_assoc]

def grant : FederalRequest := ⟨true,true,true,true,true,true,.absent,false,true,true,false⟩
def object := {grant with otherEvidence := .noParticipationOpportunity,objectionBefore30DayExpiry := true}
def pending := {grant with grantedFederal6015 := false,furnishedDetermination := false,federalActionFinal := false}

-- Day ordinals. The six-month mark and any bankruptcy suspension
-- for a US Tax Court petition are supplied as adjusted calendar facts.
structure Appeal where
  qualifyingRequest : Bool
  today : Nat
  sixMonthMark : Nat
  noticeMailed : Option Nat
  notifiedOtherOrdinal : Option Nat
  title11ProhibitionDays : Nat
  proceedingOpen : Bool
  jeopardy : Bool
  agreedWrittenUSWaiver : Bool

structure Window where
  maySeekReview : Bool
  earliestCADetermination : Option Nat
  nominalLastReview : Option Nat
  noLevyOrCourtCollection : Bool
  additionalSuspensionDays : Nat

def window (ca : Bool) (a : Appeal) : Window :=
  let extra := if !ca && a.title11ProhibitionDays > 0 then a.title11ProhibitionDays+60 else 0
  let endOrd := a.noticeMailed.map (fun n => n + if ca then 30 else 90)
  let finalDay := endOrd.map (· + extra)
  let afterNotice := a.noticeMailed.any (fun n => if ca then decide (n ≤ a.today) else decide (n < a.today))
  let p := a.qualifyingRequest && (afterNotice || a.today > a.sixMonthMark) &&
    !finalDay.any (fun n => decide (n < a.today))
  let stay := a.qualifyingRequest && !a.jeopardy && (ca || !a.agreedWrittenUSWaiver) &&
    (a.proceedingOpen || !endOrd.any (fun n => decide (n < a.today)))
  ⟨p,if ca then a.notifiedOtherOrdinal.map (· + 30) else none,finalDay,stay,60⟩

inductive RequestRelief where
  | local (x : Claim) (items : LiabilityShare) (assets : List Asset)
  | procedure (x : Appeal)
  | federalAction (x : FederalRequest)
inductive Available where
  | remedy (x : Remedy) | clocks (x : Window) | stateOnly (x : Option Link)

def consider (ca : Bool) : RequestRelief → Available
  | .local x s a => .remedy (relief ca x s a)
  | .procedure w => .clocks (window ca w)
  | .federalAction x => .stateOnly (if ca then some (links x) else none)

def innocentUS : Article "US:6015" := ⟨direct (fun _ => true) (consider false)⟩
def innocentCA : Article "CA:18533" := ⟨direct (fun _ => true) (consider true)⟩

-- §18534(a) does not use the §879 assignment test in §66(c).
structure Separate where
  notJoint : Bool
  communityOmission : Bool
  noReasonOrKnowledge : Bool
  inequitableToInclude : Bool
  inequitableTaxOrDeficiency : Bool
  actedSolelyEntitled : Bool
  notifiedNatureAndAmountBeforeExtendedDueDate : Bool

structure Allocation where
  shiftToOther : Bool
  mayRelieve : Bool
  mayDisallowCommunityBenefits : Bool

def omission (s : Separate) : Allocation :=
  let shift := s.notJoint && s.communityOmission && s.noReasonOrKnowledge && s.inequitableToInclude
  ⟨shift,!shift && s.inequitableTaxOrDeficiency,s.actedSolelyEntitled &&
    !s.notifiedNatureAndAmountBeforeExtendedDueDate⟩

def innocentSeparate : Article "CA:18534" := ⟨direct (fun _ => true) omission⟩

theorem separate_effects (s : Separate) (shift : (omission s).shiftToOther) :
    s.notJoint = true ∧ (omission s).mayRelieve = false := by
  simp [omission] at *; grind

end TaxLaw.Returns
