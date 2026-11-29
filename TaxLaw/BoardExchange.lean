import TaxLaw.DefaultAssessment
namespace TaxLaw.CountyEqualization
open SourceReading Procedure Merchants Lean
structure Exchange where
 assessorInitiator : Bool
 currentGrossValue : Nat
 fullExchangeCompliant : Bool
 initiatorLeadDays : Nat
 responseLeadDays : Nat
 completionLeadDays : Nat
 alreadyExchanged : Bool
 newIssue : Bool
 opponentConsents : Bool
 newResponsiveMaterial : Bool
 opponentRequestsContinuance : Bool
 deriving Repr,ToJson,FromJson
def canRequest (x : Exchange) := !x.assessorInitiator || x.currentGrossValue>100000
structure Rights where
 mayInitiate : Bool
 timelyPapers : Bool
 tenDayGoalMet : Bool
 sectionPermitsMatter : Bool
 continuationOnRequest : Bool
 deriving Repr,ToJson,DecidableEq
def exchange (q : Exchange) :=
 let valid := canRequest q && q.fullExchangeCompliant && q.initiatorLeadDays ≥ 30 && q.responseLeadDays ≥ 15
 let admit := !q.alreadyExchanged || !q.newIssue || q.opponentConsents || q.newResponsiveMaterial
 Rights.mk (canRequest q) valid (q.completionLeadDays ≥ 10) admit
  (admit && q.alreadyExchanged && q.newResponsiveMaterial && q.opponentRequestsContinuance)
theorem applicant_has_access (x : Exchange) (h : x.assessorInitiator=false) : canRequest x=true := by
 simp [canRequest,h]
def information (initial : Bool) (taxable : Nat) : Exchange :=
 ⟨initial,taxable,true,30,15,10,false,false,false,false,false⟩
def hearingDays (vacated faster heardByOfficer : Bool) (lead : Nat) :=
 faster || (vacated && heardByOfficer) || lead ≥ (if vacated then 10 else 45)
def requestFindings (writtenByStart paidBeforeEnd abandoned ready opposingAdopts : Bool) :=
 let original := writtenByStart && paidBeforeEnd
 (original && (!abandoned || opposingAdopts),original && abandoned && !ready)
def countyPanel : Article "CA:1601" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (supervisorsInEqualization,appealsBoard) := q
    supervisorsInEqualization || appealsBoard)⟩
def inspection : Article "CA:1602" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (interested,officeHours) := q
    interested && officeHours)⟩
def privateSegment : Article "CA:1605.4" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (deliberationAfterEvidence,tradeSecretPerjuryDeclaration,granted,limitedToSecrets) := q
    deliberationAfterEvidence || (tradeSecretPerjuryDeclaration && granted && limitedToSecrets))⟩
def penaltyJurisdiction : Article "CA:1605.5" :=
  ⟨onFacts (fun q : Bool × Nat × Bool =>
    let (timelyConnected,code,_otherIssuesGone) := q
    timelyConnected && [463,482,504].contains code)⟩
def notifyApplicant : Article "CA:1605.6" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (vacated,stipulated,heardByOfficer,days) := q
    hearingDays vacated stipulated heardByOfficer days)⟩
def informationExchange : Article "CA:1606" :=
  ⟨onFacts exchange⟩
def beforeReduction : Article "CA:1607" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (swornAndAnswered,validStipulationAccepted,waiver1608) := q
    swornAndAnswered || validStipulationAccepted || waiver1608)⟩
def examWaiver : Article "CA:1608" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (requestedInApplication,boardAssessorSatisfied,alreadyConsidered,fullyPresented) := q
    requestedInApplication && boardAssessorSatisfied && (alreadyConsidered || fullyPresented))⟩
def evidence : Article "CA:1609" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (relevant,customarilyRelied,comparableSaleTerms) := q
    (relevant && customarilyRelied,comparableSaleTerms))⟩
def subpoena : Article "CA:1609.4" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (relevantApplication,deposition) := q
    relevantApplication && !deposition)⟩
def employee : Article "CA:1609.5" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (boardEmployee,properService,days,feeTendered) := q
    if boardEmployee && properService then some (200*days,feeTendered≥200*days) else none)⟩
def protectedMaterial : Article "CA:1609.6" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (lawful408,lawful451) := q
    lawful408 && lawful451)⟩
def followComparables : Article "CA:1609.8" :=
  ⟨onFacts CountyMarket.supports⟩
def presence : Article "CA:1610.2" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (assessor,deputy) := q
    assessor || deputy)⟩
def knownFalse : Article "CA:1610.4" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (reqOrAuthForReduction,unsworn,willful,knowsFalse) := q
    if reqOrAuthForReduction && unsworn && willful && knowsFalse then some "misdemeanor" else none)⟩
def noUniformChange : Article "CA:1610.6" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (entireRoll,increaseDecrease) := q
    !(entireRoll && increaseDecrease))⟩
def oneByOne : Article "CA:1610.8" :=
  ⟨onFacts (fun q : Bool × List Nat × List Nat × Bool =>
    let (ruleNotice,applicants,valued,applicantIndependentProof) := q
    ruleNotice && applicants.all valued.contains && applicantIndependentProof)⟩
def recording : Article "CA:1611" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (party,ordered,finalDay) := q
    party && civilDay ordered ≤ civilDay finalDay+60)⟩
def writtenFindings : Article "CA:1611.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (requested,paid,dropped,prepared,adoptedWithDeposit) := q
    requestFindings requested paid dropped prepared adoptedWithDeposit)⟩
def feeWithoutLimit800 : Article "CA:1611.6" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (properRequest,absent,courtRemandForDefects,reasonableNecessaryAmount) := q
    if (properRequest && absent) || courtRemandForDefects then some reasonableNecessaryAmount else none)⟩
def paidConflict : Article "CA:1612.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (compensated,currentEnumeratedOfficer,sameCounty) := q
    compensated && currentEnumeratedOfficer && sameCounty)⟩
def mustTellClerk : Article "CA:1612.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (listedPerson,sameCounty,selfOrSpouseParentChild) := q
    listedPerson && sameCounty && selfOrSpouseParentChild)⟩
def deliverChanges : Article "CA:1614" :=
  ⟨onFacts (fun q : Nat × Nat × Bool =>
    let (firstMonday,deliveredDay,accurateAll) := q
    accurateAll && deliveredDay≤firstMonday+7)⟩
def governmentReview : Article "CA:1615" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (forGovernment,finalDay,commenced) := q
    forGovernment && withinMonths finalDay 6 commenced)⟩
def remoteAllowed : Article "CA:1616" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (remote,chapter,localRules) := q
    remote && chapter && localRules)⟩
end TaxLaw.CountyEqualization
