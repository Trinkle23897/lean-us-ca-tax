import TaxLaw.UrgentRedetermination
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure HearingPurpose where
  showExcess : Bool
  showIrreparableInjuryFromSale : Bool
  requestRelease : Bool
  requestCollectionStay : Bool
  deriving Repr, ToJson, FromJson
structure UrgentHearing where
  respondent : ReviewPetition
  issued : Date
  purposes : HearingPurpose
  application : Option Date
  written : Bool
  statesSpecificFactualGrounds : Bool
  statesSpecificLegalGrounds : Bool
  meetsBoardRules : Bool
  goodCauseForDelayShown : Bool
  lateApplicationAllowed : Bool
  pending : Bool
  propertySeizedAfterThisDeterminationIssued : Bool
  ownerConsentsToSale : Bool
  asOf : Date
  deriving Repr, ToJson, FromJson
def hearingLimit (basis : String) (q : UrgentHearing) : Option Date := do
  let p := q.respondent
  guard (jeopardySection basis == some p.originalSection && p.againstPetitioner &&
    p.served.issuer == originalOffice basis p.originalSection)
  let service ← serviceDayBy (reviewNoticeSection basis p.originalSection) p.served
  guard (q.issued.valid && q.issued.stamp ≤ service.stamp && q.asOf.valid && service.stamp ≤ q.asOf.stamp)
  return California.Statute.plusDays 30 service
def applicationHasPurpose (q : UrgentHearing) :=
  q.purposes.showExcess || q.purposes.showIrreparableInjuryFromSale ||
    q.purposes.requestRelease || q.purposes.requestCollectionStay
def hearingApplicationReady (basis : String) (q : UrgentHearing) :=
  (hearingLimit basis q).isSome && applicationHasPurpose q && q.written &&
   q.statesSpecificFactualGrounds && q.statesSpecificLegalGrounds && q.meetsBoardRules &&
   q.application.any (fun day => day.valid && q.respondent.served.day.stamp ≤ day.stamp && day.stamp ≤ q.asOf.stamp)
def hearingTimely (basis : String) (q : UrgentHearing) :=
  hearingApplicationReady basis q && (hearingLimit basis q).any (fun last =>
     q.application.any (fun d => d.stamp ≤ last.stamp))
def permitLateHearing (basis : String) (q : UrgentHearing) :=
  (hearingLimit basis q).any (fun last => last.stamp < q.asOf.stamp) &&
    !hearingTimely basis q && q.goodCauseForDelayShown
def hearingAccepted (basis : String) (q : UrgentHearing) :=
  hearingTimely basis q || (permitLateHearing basis q && q.lateApplicationAllowed &&
                            hearingApplicationReady basis q)
-- Unlike a formal petition for redetermination, an application is independent
-- of the time of deposit and of the existence of a formal petition.
def hearingSecurityDate (q : UrgentHearing) : Option Date := do
  let p := q.respondent
  let s ← p.security
  if s.requiredCents == 0 then return p.served.day
  guard (s.heldBy == expeditedOffice p.originalSection && s.acceptedForm &&
         s.requiredCents ≤ s.deliveredCents)
  let deposited ← s.depositedOn
  guard (deposited.valid && p.served.day.stamp ≤ deposited.stamp && deposited.stamp ≤ q.asOf.stamp)
  return deposited
def generalStayByHearing (basis : String) (q : UrgentHearing) :=
  hearingAccepted basis q && q.pending && (hearingSecurityDate q).any (fun d =>
    d.stamp ≤ (California.Statute.plusDays 10 q.respondent.served.day).stamp)
-- Implementing rule 35031(b) recognizes owner consent and also restricts sale
-- in the first thirty days even if no application is pending.
def protectedSale (basis : String) (q : UrgentHearing) :=
  q.propertySeizedAfterThisDeterminationIssued && !q.ownerConsentsToSale &&
    ((hearingLimit basis q).any (fun last => q.asOf.stamp ≤ last.stamp) ||
     (hearingTimely basis q && q.pending))
def hearingProcedure (basis finalSection securitySection : String) (q : UrgentHearing) :=
  let f := hearingLimit basis q
  let eligible := jeopardySection basis == some q.respondent.originalSection && q.respondent.againstPetitioner
  let accepted := hearingAccepted basis q
  let pending := accepted && q.pending
  let securityLimit := California.Statute.plusDays 10 q.respondent.served.day
  [clause eligible False
     (Effect.instruction "Submit in writing within 30 days after service with specific factual and legal grounds. Filing and obtaining a hearing require no security."),
   clause f.isSome False (.deadline (f.getD q.asOf)),
   clause (eligible && f.isNone) False (.review "Check issuance, service and valuation dates."),
   clause (permitLateHearing basis q) False (.instruction "Board may allow late filing and grant a hearing upon good cause."),
   clause accepted False (.instruction "Application qualifies for an administrative hearing."),
   clause (eligible && q.application.isSome && !accepted) False (.review "Check purposes, grounds, timely filing and any allowance for good cause."),
   clause accepted False (.instruction ("Application does not change finality, penalties or interest under §" ++ finalSection ++ ".")),
   clause pending False (.instruction ("Apply the ten-day security period of §" ++ securitySection ++ " to any broader stay.")),
   clause pending False (.deadline securityLimit),
   clause (generalStayByHearing basis q) False (.instruction "Stay other collection activity pending the hearing on the secured application."),
   clause pending (generalStayByHearing basis q)
     (.instruction "Filing alone leaves other collection activities available, subject to any separate stay."),
   clause (protectedSale basis q) False (.instruction "Defer sale of property seized after issuance, subject to Rule 35031(b)."),
   clause (pending && q.propertySeizedAfterThisDeterminationIssued) False
      (.instruction "Storage while the application is pending is at the applicant's expense under Rule 35031(b)."),
   clause (pending && !hearingTimely basis q && q.propertySeizedAfterThisDeterminationIssued) False
      (.review "Check sale protection for a late application admitted for cause under Rule 35031(b)."),
   clause (pending && (hearingSecurityDate q).any (fun d => securityLimit.stamp < d.stamp)) False
      (.instruction "Consider a discretionary collection stay after late security under Rule 35031(c).")]
def urgentHearingRows (src basis finalSection securitySection : String) (q : UrgentHearing) : Plan Effect :=
  let subject := jeopardySection basis == some q.respondent.originalSection && q.respondent.againstPetitioner
  let request (purpose : Bool) (text : String) := directRow (subject && purpose) text
  let beginning := [
    directRow subject "The respondent may apply for a hearing under board rules on one or more specified grounds.",
    request q.purposes.showExcess "Seek to establish that the assessment is excessive.",
    request q.purposes.showIrreparableInjuryFromSale "Show irreparable injury to delay, pending hearing, sale of all or part of property subject to seizure after issuance.",
    request q.purposes.requestRelease "Request release of all or part of the property."]
  let stay := request q.purposes.requestCollectionStay "Request a stay of collection."
  let procedure := hearingProcedure basis finalSection securitySection q
  ⟨src,beginning ++ if src == "32313" || src == "7700.5" then [stay ++ procedure] else [stay,procedure]⟩
def urgentHearingExample (basis : String) : UrgentHearing :=
  let p := {urgentExample basis with filed := none, security := none, orderIssued := none, orderNotice := none}
  ⟨p,⟨2025,4,14⟩,⟨true,true,true,true⟩,some ⟨2025,5,15⟩,true,true,true,true,
   false,false,true,true,false,⟨2025,5,17⟩⟩
theorem hearing_does_not_require_security :
    let basis := "30201"
    let q := urgentHearingExample basis
    let secured := {q with respondent := {q.respondent with security := (urgentExample basis).security}}
    hearingAccepted basis q ∧ !generalStayByHearing basis q ∧ protectedSale basis q ∧
    !protectedSale basis {q with ownerConsentsToSale := true} ∧
    !timelyProperPetition basis secured.respondent ∧ generalStayByHearing basis secured := by decide +kernel
theorem thirty_day_and_discretion :
    let basis := "32271"
    let q := {urgentHearingExample basis with application := some ⟨2025,5,16⟩,goodCauseForDelayShown := true}
    !hearingTimely basis q ∧ permitLateHearing basis q ∧ !hearingAccepted basis q ∧
    hearingAccepted basis {q with lateApplicationAllowed := true} ∧
    !hearingAccepted basis {q with lateApplicationAllowed := true,statesSpecificLegalGrounds := false} := by decide +kernel
end TaxLaw.StateProcedureLaw
