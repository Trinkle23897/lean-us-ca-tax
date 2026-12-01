import TaxLaw.ReviewEvidence
import TaxLaw.PreparerAssessments

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)

inductive InformationAct where
  | disclosure
  | useForChapterOnePreparation
  | useForSamePersonsStateLocalReturnOrEstimatedDeclaration
  | useForSamePersonsTerritorialOrForeignReturn
  | otherUse
  deriving Repr, ToJson, FromJson, DecidableEq

inductive PeerReviewer where
  | attorney | cpa | enrolledAgent | enrolledActuary | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure PeerReview where
  qualityOfTaxPreparationAccountingOrAudit : Bool
  reviewer : PeerReviewer
  eligibleToPracticeBeforeIRS : Bool
  necessaryForReviewOnly : Bool
  identifyingReportConfinedToReviewerAndPreparer : Bool
  identitiesAndReviewLoggedByPreparer : Bool
  identifyingRecordsKeptByReviewerOrStaffAfterReview : Bool
  deriving Repr, ToJson, FromJson

def permittedPeerReview (x : PeerReview) :=
  x.qualityOfTaxPreparationAccountingOrAudit && x.reviewer != .other && x.eligibleToPracticeBeforeIRS &&
    x.necessaryForReviewOnly && x.identifyingReportConfinedToReviewerAndPreparer &&
    x.identitiesAndReviewLoggedByPreparer && !x.identifyingRecordsKeptByReviewerOrStaffAfterReview

structure WrittenPermission where
  signed : Date
  signedBeforeActIfSameDay : Bool
  expiresBefore : Option Date
  writtenKnowingVoluntaryAndSignatureVerified : Bool
  partiesInformationPurposeAndRecipientCovered : Bool
  separatePermissionsOrPermittedNonIndividualFormat : Bool
  formSpecificNoticesAndCopyOrPrintSaveOffered : Bool
  requestForUnrelatedBusiness : Bool
  completedReturnAlreadyPresentedOrSimilarRequestRefused : Bool
  restrictedForeignDisclosureOf1040Number : Bool
  requiredSafeguardsAndTheirVerification : Bool
  entireReturnDisclosure : Bool
  rightToLimitInConsent : Bool
  deriving Repr, ToJson, FromJson

def priorConsent (day : Date) (c : WrittenPermission) : Option Bool := do
  guard (day.valid && c.signed.valid && c.expiresBefore.all Date.valid)
  let expires := c.expiresBefore.getD (Procedure.months c.signed 12)
  let prior := c.signed.stamp < day.stamp || (c.signed == day && c.signedBeforeActIfSameDay)
  return prior && day.stamp < expires.stamp && c.writtenKnowingVoluntaryAndSignatureVerified &&
    c.partiesInformationPurposeAndRecipientCovered && c.separatePermissionsOrPermittedNonIndividualFormat &&
    c.formSpecificNoticesAndCopyOrPrintSaveOffered &&
    !(c.requestForUnrelatedBusiness && c.completedReturnAlreadyPresentedOrSimilarRequestRefused) &&
    (!c.restrictedForeignDisclosureOf1040Number || c.requiredSafeguardsAndTheirVerification) &&
    (!c.entireReturnDisclosure || c.rightToLimitInConsent)

inductive InformationPermission where
  | withinCompellingCourtOrder
  | underOtherCodeProvisionOrItsRegulation
  | toIRSEmployee
  | sameFirmReturnPreparationWithinUnitedStates
  | necessaryCrimeReportToProperOfficial
  | peer (review : PeerReview)
  | consent (document : WrittenPermission)
  | otherRegulatoryGroundPending
  deriving Repr, ToJson, FromJson

def permittedAct (a : InformationAct) (day : Date) : InformationPermission → Option Bool
  | .withinCompellingCourtOrder | .underOtherCodeProvisionOrItsRegulation |
    .toIRSEmployee | .necessaryCrimeReportToProperOfficial => some (a == .disclosure)
  | .sameFirmReturnPreparationWithinUnitedStates => some (a != .otherUse)
  | .peer r => some (permittedPeerReview r)
  | .consent c => priorConsent day c
  | .otherRegulatoryGroundPending => none

structure ActGroup where
  day : Date
  /-- Count distinct acts sharing these facts, including preparer status. -/
  count : Nat
  preparationBusinessServicesOrCompensation : Bool
  reviewRecipient : Bool
  furnishedInConnectionWithChapterOneReturn : Bool
  act : InformationAct
  permissions : List InformationPermission
  connectedToTaxpayerIdentityCrime : Bool
  deriving Repr, ToJson, FromJson

def chargedAct (x : ActGroup) : Option Bool :=
  let covered := x.preparationBusinessServicesOrCompensation || x.reviewRecipient
  let chargeable := x.act == .disclosure || x.act == .otherUse
  if !covered || !x.furnishedInConnectionWithChapterOneReturn || !chargeable || x.count == 0 then
    some false
  else
    let permissions := x.permissions.map (permittedAct x.act x.day)
    if permissions.contains (some true) then some false
    else if permissions.contains none then none else some true

structure DisclosureYear where
  /-- All entries concern the same preparer. -/
  calendarYear : Nat
  entries : List ActGroup
  deriving Repr, ToJson, FromJson

def chargedActs (q : DisclosureYear) : Option (Nat × Nat) := do
  guard (q.calendarYear ≥ 2020 && q.entries.all (·.day.valid))
  let entries := q.entries.filter (fun x => x.day.year == q.calendarYear)
  guard (entries.all (fun x => (chargedAct x).isSome))
  let charged := entries.filter (fun x => chargedAct x == some true)
  let subtotal (crime : Bool) :=
    ((charged.filter (fun x => x.connectedToTaxpayerIdentityCrime == crime)).map (·.count)).sum
  return (subtotal false,subtotal true)

def disclosureTerms (q : DisclosureYear) : List (Norm Effect) :=
  let totals := chargedActs q
  let (ordinary,crime) := totals.getD (0,0)
  [clause totals.isNone False
     (.missing "Applicable year, consent dates, or unresolved permission under Treasury regulations."),
   clause totals.isSome False (.units "unexcepted ordinary uses and disclosures" ordinary),
   clause totals.isSome False (.units "unexcepted acts connected to taxpayer identity crime" crime),
   clause totals.isSome False (.cents (100*Preparers.dataMisuse ordinary crime))]

def unrelatedUse : ActGroup :=
  ⟨⟨2026,3,1⟩,BusinessCreditsLaw.ordinaryFiling.misuses,true,false,true,.otherUse,[],false⟩

def agentYear : DisclosureYear :=
  ⟨2026,[unrelatedUse,{unrelatedUse with
    act := .disclosure, connectedToTaxpayerIdentityCrime := true
    count := BusinessCreditsLaw.ordinaryFiling.identityCrime},
    {unrelatedUse with count := 1, act := .disclosure, permissions := [.withinCompellingCourtOrder]}]⟩

def dataDisclosureReview : Rule := rule disclosureTerms agentYear

theorem statutory_permissions_and_two_caps :
    let peer : PeerReview := ⟨true,.enrolledAgent,true,true,true,true,false⟩
    let valid : WrittenPermission := ⟨⟨2025,3,2⟩,true,none,true,true,true,true,false,false,false,false,false,false⟩
    chargedAct {unrelatedUse with permissions := [.withinCompellingCourtOrder]} = some true ∧
    chargedAct {unrelatedUse with act := .useForSamePersonsStateLocalReturnOrEstimatedDeclaration} = some false ∧
    chargedAct {unrelatedUse with permissions := [.peer peer]} = some false ∧
    chargedAct {unrelatedUse with permissions := [.peer {peer with reviewer := .other}]} = some true ∧
    priorConsent ⟨2026,3,1⟩ valid = some true ∧ priorConsent ⟨2026,3,2⟩ valid = some false ∧
    chargedAct {unrelatedUse with permissions := [.otherRegulatoryGroundPending]} = none ∧
    chargedActs agentYear = some (45,60) ∧ Preparers.dataMisuse 45 60 = 60000 := by decide +kernel

end TaxLaw.ReviewCorporate
