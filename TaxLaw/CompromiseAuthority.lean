import TaxLaw.CompromiseLiabilities
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure CollectionCapacity where
  demonstratedPresentMeans : Bool
  collectibleAssetValueCents : Nat
  additionalCollectiblePresentIncomeCents : Nat
  demonstratedProspects : Bool
  reasonableProspectWithinReasonablePeriod : Bool
  potentialAdditionalCollectibleCents : Nat
  agencyFindsInStateInterest : Option Bool
  deriving Repr, ToJson, FromJson
def currentMeans (f : CollectionCapacity) :=
  f.collectibleAssetValueCents + f.additionalCollectiblePresentIncomeCents
def meetsPresentMeans (d : CompromisedDebt) (f : CollectionCapacity) :=
  f.demonstratedPresentMeans && min d.unpaid.sum (currentMeans f) ≤ d.offerAllocation.sum
def noGreaterRecovery (d : CompromisedDebt) (f : CollectionCapacity) :=
  f.demonstratedProspects && (!f.reasonableProspectWithinReasonablePeriod ||
     min d.unpaid.sum (currentMeans f + f.potentialAdditionalCollectibleCents) ≤ d.offerAllocation.sum)
structure EvasionFacts where
  felonyEvasionConvictionUnderPartInPeriod : Bool
  partnershipAccount : Bool
  provesNotResponsible : Bool
  intentClearlyAttributableToPartner : Bool
  waiverGranted : Bool
  deriving Repr, ToJson, FromJson
def fraudMinimum (d : CompromisedDebt) :=
  if d.fraudOrEvasionPenaltyCents == 0 then 0 else d.unpaid.charges.principal + d.fraudOrEvasionPenaltyCents
def mayWaiveMinimum (f : EvasionFacts) :=
  f.partnershipAccount && f.provesNotResponsible && f.intentClearlyAttributableToPartner
def satisfiesMinimum (k : CompromiseProgram) (d : CompromisedDebt) (f : EvasionFacts) :=
   !hasEvasionLimit k || fraudMinimum d ≤ d.offerAllocation.sum || (mayWaiveMinimum f && f.waiverGranted)
def tobaccoPledgeBroken (p : OfferOrigin) :=
  p.signedNoFurtherOutOfStatePurchasesUnderPerjury && p.continuesPurchasesAfterOath
def tobaccoCondition (k : CompromiseProgram) (p : OfferOrigin) :=
  k != .excise (.program .tobacco) || (!tobaccoPledgeBroken p &&
   (!p.outOfStateUntaxedTobaccoForOwnUse || p.signedNoFurtherOutOfStatePurchasesUnderPerjury))

inductive OfferMaker where
  | director | directorsDelegate | executiveAndCounsel | jointDelegates | boardItself | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure OfferDecision where
  maker : OfferMaker
  recordedOn : Date
  result : TraderRights.Vote
  deriving Repr, ToJson, FromJson
structure OfferApplication where
  submittedOn : Date
  asOf : Date
  debt : CompromisedDebt
  origin : OfferOrigin
  means : CollectionCapacity
  evasion : EvasionFacts
  delegationByBoardResolution : Bool
  jointRecommendationSubmitted : Option Date
  decision : Option OfferDecision
  deriving Repr, ToJson, FromJson
def offerApprover (k : CompromiseProgram) (q : OfferApplication) : SharedRemedies.Official :=
  let reduction := principalReduction q.debt
  if k == .excise (.program .alcohol) then .jointOrDelegates
  else if !(qualifyingArticles k).isEmpty then .directorOrDelegates
  else if reduction ≤ 750000 then .jointOrDelegates
  else if reduction < 1000000 && q.delegationByBoardResolution && q.jointRecommendationSubmitted.isNone then .joint
  else .boardOnRecommendation
def makerAuthorized (expected : SharedRemedies.Official) (actor : OfferMaker) : Bool :=
  match expected with
  | .directorOrDelegates => actor == .director || actor == .directorsDelegate
  | .jointOrDelegates => actor == .executiveAndCounsel || actor == .jointDelegates
  | .joint => actor == .executiveAndCounsel
  | .boardOnRecommendation => actor == .boardItself
def toCompromiseBoard (k : CompromiseProgram) (q : OfferApplication) : Option Date := do
  guard (offerApprover k q == .boardOnRecommendation)
  let submitted ← q.jointRecommendationSubmitted
  guard (submitted.valid && q.submittedOn.stamp ≤ submitted.stamp && submitted.stamp ≤ q.asOf.stamp)
  return submitted
def effectiveOfferVote (k : CompromiseProgram) (q : OfferApplication) : Option OfferDecision := do
  let vote ← q.decision
  let authority := offerApprover k q
  guard (makerAuthorized authority vote.maker && vote.recordedOn.valid &&
         q.submittedOn.stamp ≤ vote.recordedOn.stamp && vote.recordedOn.stamp ≤ q.asOf.stamp)
  if authority == .boardOnRecommendation then
    let submitted ← toCompromiseBoard k q
    guard (Procedure.withinDays (civilDay submitted) 45 (civilDay vote.recordedOn))
  return vote
def compromiseDate (k : CompromiseProgram) (q : OfferApplication) :=
  let deadline := (toCompromiseBoard k q).map (California.Statute.plusDays 45)
  ((effectiveOfferVote k q).map (·.recordedOn)).getD (Procedure.earlier q.asOf deadline)
def offerVersionApplies (k : CompromiseProgram) (v : OfferText) (q : OfferApplication) :=
  q.submittedOn.valid && q.asOf.valid && q.submittedOn.stamp ≤ q.asOf.stamp &&
   inOfferEdition k v (compromiseDate k q)
def offerCanBeConsidered (k : CompromiseProgram) (v : OfferText) (q : OfferApplication) :=
  offerVersionApplies k v q && finalDebtBy k q.debt (compromiseDate k q) &&
    basisForOffer k v q.origin &&
    !(hasEvasionLimit k && q.evasion.felonyEvasionConvictionUnderPartInPeriod) &&
    !(k == .excise (.program .tobacco) && tobaccoPledgeBroken q.origin)
def eligibleCompromise (k : CompromiseProgram) (v : OfferText) (q : OfferApplication) :=
  let d := q.debt
  offerCanBeConsidered k v q && eachWithin d.offerAllocation d.unpaid &&
    d.fraudOrEvasionPenaltyCents ≤ d.unpaid.charges.penalty && tobaccoCondition k q.origin &&
    meetsPresentMeans d q.means && noGreaterRecovery d q.means &&
    q.means.agencyFindsInStateInterest == some true && satisfiesMinimum k d q.evasion
def decideOffer (k : CompromiseProgram) (v : OfferText) (q : OfferApplication) : TraderRights.Action :=
  let age := (toCompromiseBoard k q).map (fun day => civilDay q.asOf - civilDay day)
  let vote := (effectiveOfferVote k q).map (·.result)
  if offerVersionApplies k v q && vote == some .reject then .rejected else
     TraderRights.action (eligibleCompromise k v q) age vote
def offerExample (k : CompromiseProgram) (text : OfferText) : OfferApplication :=
  let year := if text == .from2028 then 2028 else 2025
  let joint := (qualifyingArticles k).isEmpty || k == .excise (.program .alcohol)
  let d : CompromisedDebt := ⟨(underlyingParts k).headD "", administeredPart k, some ⟨year,1,3⟩,
     ⟨⟨820000,50000,300⟩,0,0⟩, ⟨⟨70000,0,0⟩,0,0⟩,0,70000⟩
  let origin := if text == .until2028 then
      {formerOwnerExample with
         discontinuedOrTransferred := false, seeksQualifiedCompromise := true
         noReimbursementEvidenceFoundByAgency := true, articleStartsAt := (qualifyingArticles k).headD 0}
    else formerOwnerExample
  ⟨⟨year,1,4⟩,⟨year,4,1⟩,d,origin,⟨true,20000,50000,true,false,0,some true⟩,
   ⟨false,false,false,false,false⟩,false,none,
   some ⟨if joint then .executiveAndCounsel else .director,⟨year,2,1⟩,.approve⟩⟩
theorem boundaries_of_joint_delegation :
    let q := {offerExample .income .standing with delegationByBoardResolution := true}
    let vary := fun n => {q with debt := {q.debt with unpaid := ⟨⟨n+70000,50000,300⟩,0,0⟩}}
    offerApprover .income (vary 750000) = .jointOrDelegates ∧
    offerApprover .income (vary 750001) = .joint ∧
    offerApprover .income (vary 999999) = .joint ∧
    offerApprover .income (vary 1000000) = .boardOnRecommendation ∧
    !makerAuthorized .joint .jointDelegates := by decide +kernel
theorem proposed_waiver_and_increased_recovery :
    let k := CompromiseProgram.excise (.program .tobacco)
    let p := offerExample k .until2028
    let q := {p with
       debt := {p.debt with fraudOrEvasionPenaltyCents := 100}
       evasion := ⟨false,true,true,true,true⟩}
    eligibleCompromise k .until2028 q ∧
    !eligibleCompromise k .until2028 {q with evasion := {q.evasion with waiverGranted := false}} ∧
    !eligibleCompromise k .until2028 {q with evasion := {q.evasion with partnershipAccount := false}} ∧
    !eligibleCompromise k .until2028 {q with means := ⟨true,20000,50000,true,true,1,some true⟩} :=
    by decide +kernel
theorem approval_after_board_silence :
    let e := offerExample .income .standing
    let p := {e with
      debt := {e.debt with unpaid := ⟨⟨1200000,50000,300⟩,0,0⟩}
      decision := none, jointRecommendationSubmitted := some ⟨2025,1,10⟩}
    decideOffer .income .standing {p with asOf := ⟨2025,2,24⟩} = .pending ∧
    decideOffer .income .standing {p with asOf := ⟨2025,2,25⟩} = .deemed ∧
    decideOffer .income .standing {p with decision := some ⟨.boardItself,⟨2025,2,24⟩,.reject⟩} = .rejected ∧
    decideOffer .income .standing {p with decision := some ⟨.boardItself,⟨2025,2,25⟩,.reject⟩} = .deemed :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
