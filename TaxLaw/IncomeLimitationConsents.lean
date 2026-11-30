import TaxLaw.IndividualClaimClocks
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive ExtensionMaker where
  | ftbWrittenUnderArticle3 | irsCommissionerIncomeTax | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure AssessmentConsent where
  maker : ExtensionMaker
  executed : Date
  through : Date
  sameTaxYear : Bool
  executedBySameDayEvent : Bool
  deriving Repr, ToJson, FromJson
structure WaiverRequest where
  made : Date
  advisedRightToRefuse : Bool
  advisedRightToLimitPeriod : Bool
  deriving Repr, ToJson, FromJson
structure LimitationConsents where
  claim : IncomeClaimClock
  duty : ReturnDuty
  periodEnd : Date
  -- Additional applicable NPA periods, e.g. a demonstrated six-year
  -- period under §19058. Use only for an assessment with a finite limit.
  furtherNpaLimits : List Date
  signedInOrder : List AssessmentConsent
  ftbRequests : List WaiverRequest
  deriving Repr, ToJson, FromJson
def waiverReturnDate (q : LimitationConsents) :=
  let r := q.claim.returnAccount
  assessedFilingDate ⟨q.duty,q.periodEnd,r.unextendedDue,r.filedOn,
    q.claim.prescribedPayment,q.claim.actualPayment,19065⟩
structure ResultOfWaivers where
  assessmentEnd : Date
  stateEnd19067 : Option Date
  qualifyingState19308 : Bool
  federalEnd19065 : Option Date
  deriving Repr, DecidableEq
def agreedWithIRS (filed federalThrough : Date) :=
  Remedy.laterDate (Procedure.months filed 48) (Procedure.months federalThrough 6)
def applyConsent (q : LimitationConsents) (filed : Date)
    (current : ResultOfWaivers) (w : AssessmentConsent) : ResultOfWaivers :=
  let executed := w.executed
  if !w.sameTaxYear || executed.stamp > q.claim.eventDate.stamp ||
       (executed == q.claim.eventDate && !w.executedBySameDayEvent) then current
  else if w.maker == .irsCommissionerIncomeTax then
    let longer := agreedWithIRS filed w.through
    {current with
       assessmentEnd := Remedy.laterDate current.assessmentEnd longer
       federalEnd19065 := some (Remedy.withConsent longer current.federalEnd19065)}
  else if w.maker == .ftbWrittenUnderArticle3 &&
      (withClosures current.assessmentEnd q.claim.qualifyingClosures).any (fun d => executed.stamp ≤ d.stamp) &&
      current.assessmentEnd.stamp < w.through.stamp then
    let timely := (incomeOrdinaryEnd q.claim).any (fun d => executed.stamp ≤ d.stamp)
    {current with
      assessmentEnd := w.through, stateEnd19067 := some w.through
      qualifyingState19308 := current.qualifyingState19308 || timely}
  else current
def resultOfConsents (q : LimitationConsents) : Option ResultOfWaivers := do
  let filed ← waiverReturnDate q
  let waivers := q.signedInOrder
  guard (q.claim.eventDate.valid && q.furtherNpaLimits.all Date.valid &&
    q.claim.returnAccount.filedOn.any (·.stamp ≤ q.claim.eventDate.stamp) &&
    waivers.all (fun w => w.executed.valid && w.through.valid && w.executed.stamp ≤ w.through.stamp) &&
    (waivers.zip waivers.tail).all (fun (a,b) => a.executed.stamp ≤ b.executed.stamp))
  let ordinary := Procedure.months filed 48
  let initial := q.furtherNpaLimits.foldl Remedy.laterDate ordinary
  return waivers.foldl (applyConsent q filed) ⟨initial,none,false,none⟩
def claimByAgreement (q : LimitationConsents) : Option Date := do
  guard (validIncomeDates q.claim)
  let w ← resultOfConsents q
  guard (w.qualifyingState19308 || w.federalEnd19065.isSome)
  let first ← waiverReturnDate q
  withClosures (extendClaim q.claim first w.assessmentEnd) q.claim.qualifyingClosures
def requestsWithinScope (q : LimitationConsents) :=
  q.ftbRequests.filter (fun r => r.made.valid && r.made.stamp ≥ 20010101 && r.made.stamp ≤ q.claim.eventDate.stamp)
def missingWaiverNotice (q : LimitationConsents) :=
  (requestsWithinScope q).any (fun r => !r.advisedRightToRefuse || !r.advisedRightToLimitPeriod)
def consentPeriodRows (src : String) (q : LimitationConsents) : Plan Effect :=
  let w := resultOfConsents q
  let state := w.bind (·.stateEnd19067)
  let eligible := w.any (·.qualifyingState19308)
  let us := w.bind (·.federalEnd19065)
  let ordinary := incomeOrdinaryEnd q.claim
  let applied := claimByAgreement q
  let before := ordinary.isSome && w.isSome && !eligible && us.isNone
  let cutoff (d : Option Date) := clause d.isSome False (Effect.deadline (d.getD q.claim.eventDate))
  let check := clause w.isNone False (Effect.review "Check the applicable assessment periods, actual filing and chronological consents.")
  let rows := if src == "19065" then
      [[clause us.isSome False (Effect.instruction "For federal extension or renewal use the later of four years from filing or six months after the federal agreed period."),
        cutoff (us.bind (fun d => withClosures d q.claim.qualifyingClosures)),check]]
    else if src == "19067" then
      [[clause state.isSome False (.instruction "Assess through the written extended period. A timely written renewal can further extend it."),
        cutoff state,check],
       [clause (!(requestsWithinScope q).isEmpty) False (.instruction "Each request must advise of the right to refuse the extension or limit it to a particular period."),
        clause (missingWaiverNotice q) False (.instruction "One or more required notices are incomplete.")],
       directRow (!(requestsWithinScope q).isEmpty) "These amendments govern each request made after December 31, 2000."]
    else if src == "19308" then
      [[clause applied.isSome False (.instruction "Use the assessment notice period under the same circumstances for claims and for credits or refunds without a claim."),
        cutoff applied,
        clause (preservingEvent false q.claim && withinIncomeTerm q.claim applied) False (.instruction "Action within agreed period."),check],
       directRow eligible "Taxpayer agreed in writing under Article 3 during the §19306 period.",
       directRow us.isSome "Taxpayer agreed with the United States Commissioner to extend or renew the federal income-tax deficiency period."]
    else [[clause before False (.instruction "In advance of a qualifying agreement apply §19306 to the claim, credit or refund."),
           clause before False (.deadline (ordinary.getD q.claim.eventDate)),check]]
  ⟨src,rows⟩
def consentExample (day : Nat) : LimitationConsents :=
  ⟨{extendedClaimClock with disability := ReturnsAndCollectionLaw.activeHistory,eventDate := ⟨2030,5,day⟩},
    .individualPart10,⟨2025,12,31⟩,[],
    [⟨.ftbWrittenUnderArticle3,⟨2030,5,5⟩,⟨2031,1,1⟩,true,true⟩,
     ⟨.irsCommissionerIncomeTax,⟨2030,5,9⟩,⟨2031,3,31⟩,true,true⟩],
    [⟨⟨2030,5,2⟩,true,false⟩]⟩
theorem consent_effective_and_renewed :
    claimByAgreement (consentExample 4) = none ∧
    claimByAgreement (consentExample 5) = some ⟨2031,1,1⟩ ∧
    claimByAgreement (consentExample 9) = some ⟨2031,9,30⟩ ∧
    missingWaiverNotice (consentExample 9) ∧
    claimByAgreement {(consentExample 5) with signedInOrder :=
      [⟨.ftbWrittenUnderArticle3,⟨2030,5,5⟩,⟨2031,1,1⟩,true,false⟩]} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
