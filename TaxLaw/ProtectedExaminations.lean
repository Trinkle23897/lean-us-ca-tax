import TaxLaw.MarketEntries
import TaxLaw.AgencyFunctions
import TaxLaw.SoftwareRecords

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)


deriving instance Repr, ToJson, FromJson for Examination.Church
inductive ChurchReview where
  | status | unrelated | activities | chapterOther
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ChurchExclusion where
  | none | criminal | thirdPerson | jeopardy | willful | knowingNonfiling
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ChurchEvidence where
  | churchRecords | religiousActivities | summons7609 | governmentRecords
  deriving Repr, DecidableEq, ToJson, FromJson

inductive SoftwareClass where
  | code | notes | communications | executable | manual | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure PriorReview where
  noticeForCompletionPeriod : California.Date
  qualifyingSuspensionDays : Nat
  completedOrExpired : Bool
  imposedChange : Bool
  sameOrSimilar : Bool
  secretaryWrittenApproval : Bool
  deriving Repr, ToJson, FromJson

structure ChurchProcess where
  notices : Examination.Church
  concern : ChurchReview
  exception : ChurchExclusion
  evidence : ChurchEvidence
  prior : Option PriorReview
  churchClaim : Bool
  association : Bool
  recordsNecessaryForTax : Bool
  activityNecessaryForStatus : Bool
  additionalMaterial : Bool
  currentExamInitiallyProper : Bool
  validInquiryContents : Bool
  validExamContents : Bool
  counselWrittenComplianceAndApproval : Bool
  substantialNotice : Bool
  substantialConference : Bool
  approvalRequired : Bool
  correctingStepsFound : Bool
  nonexemptInRecentThree : Bool
  chapter66Open : Bool
  taxYearRankEndingBeforeExamNotice : Nat
  churchSuitDays : Nat
  summonsSuitDays : Nat
  orderDays : Nat
  requestDaysPastTwenty : Nat
  requestSixMonthCap : Nat
  agreedDays : Nat
  deriving Repr, ToJson, FromJson

structure SoftwareAccess where
  request : Examination.Software
  materials : SoftwareClass
  courtEnforcement : Bool
  externalPersonnel : Bool
  endOfUse : Bool
  ownerOrCourtPermitsRemoval : Bool
  developer : Bool
  related267Or707b : Bool
  deriving Repr, ToJson, FromJson

structure ChurchDecision where
  inquiryMayBegin : Bool
  nextUnrestricted : Option California.Date
  firstNotice : California.Date
  firstExamination : Option California.Date
  counselObjectionThrough : Option California.Date
  finishBy : California.Date
  yearsBack : Option Nat
  withinPeriod : Bool
  revocationOrAssessmentCleared : Bool
  stay : Bool
  deriving Repr, DecidableEq, ToJson

def nextChurchReview (p : PriorReview) : Option California.Date := do
  guard (p.completedOrExpired && !p.imposedChange && p.sameOrSimilar && !p.secretaryWrittenApproval)
  return California.Statute.plusDays p.qualifyingSuspensionDays (Procedure.months p.noticeForCompletionPeriod 60)

-- Days in the suspension categories are disjoint and exclude any enforcement stay under (e)(1).
def churchProcess (x : ChurchProcess) : Option ChurchDecision := do
  guard ((x.churchClaim || x.association) && x.exception == .none)
  let n := x.notices
  let restricted := x.prior.bind nextChurchReview
  let may := n.officialRecordedBelief && x.validInquiryContents &&
    !(restricted.any fun d => n.validInquiryNotice.stamp < d.stamp)
  let timely := California.Statute.plusDays 15 n.validInquiryNotice
  let windows := Examination.windows n
  let scope := match x.evidence with
    | .churchRecords => x.recordsNecessaryForTax
    | .religiousActivities => x.activityNecessaryForStatus
    | _ => false
  let exam := may && scope && (!x.additionalMaterial || x.currentExamInitiallyProper) &&
    x.validExamContents && n.examinationNoticeBothRecipients.any (fun d => timely.stamp ≤ d.stamp)
  let suspended := x.churchSuitDays+x.summonsSuitDays+x.orderDays+x.agreedDays+
    min x.requestDaysPastTwenty x.requestSixMonthCap
  let years := match x.concern with
    | .status => some (if x.nonexemptInRecentThree then 6 else 3)
    | .unrelated => some 6
    | _ => none
  let r := x.taxYearRankEndingBeforeExamNotice
  let period := x.chapter66Open && (years.isNone ||
    (n.examinationNoticeBothRecipients.isSome && r != 0 && r ≤ years.getD 0))
  let compliance := x.substantialNotice && x.substantialConference &&
    (!x.approvalRequired || x.counselWrittenComplianceAndApproval)
  return ⟨may,restricted,timely,if exam then windows.1 else none,
    n.examinationNoticeBothRecipients.map (California.Statute.plusDays 15),
    California.Statute.plusDays suspended windows.2,years,period,
    x.counselWrittenComplianceAndApproval,!compliance && !x.correctingStepsFound⟩

def churchSample (notice : Nat) : ChurchProcess :=
  ⟨⟨true,⟨2025,1,1⟩,some ⟨2025,1,notice⟩,true,true⟩,.status,.none,.churchRecords,none,
    true,false,true,false,false,true,true,true,true,true,true,true,false,false,true,
    4,0,0,0,0,181,0⟩

theorem church_notice_fifteen :
    ((churchProcess (churchSample 15)).bind (·.firstExamination)) = none ∧
    ((churchProcess (churchSample 16)).bind (·.firstExamination)) = some ⟨2025,1,31⟩ := by
  decide +kernel

theorem church_fourth_year :
    ((churchProcess (churchSample 16)).map (·.withinPeriod)) = some false ∧
    ((churchProcess {churchSample 16 with nonexemptInRecentThree := true}).map (·.withinPeriod)) = some true := by
  decide +kernel

def softwareSample : SoftwareAccess :=
  ⟨(Examination.fileHeld 181 true).us,.code,true,true,false,false,true,false⟩

inductive ReviewControl where
  | process (v : Option ChurchDecision)
  | software (v : Examination.Restriction) (atOwner : Bool) (externalAgreement : Bool) (returnCopies : Bool)
  deriving Repr, DecidableEq, ToJson

def taxSourceClass (x : SoftwareAccess) :=
  x.materials == .code || x.materials == .notes || x.materials == .communications

def churchLimitValue (x : ChurchProcess) : ReviewControl :=
  .process (churchProcess x)

def softwareDutiesValue (x : SoftwareAccess) : ReviewControl :=
  let d := Examination.restriction x.request
  let p := d.examinationCustodyProtections
  .software d (p && taxSourceClass x && !x.ownerOrCourtPermitsRemoval)
    (p && x.externalPersonnel) (p && x.endOfUse)


def churchLimitRows (x : ChurchProcess) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let n := x.notices
  let d := churchProcess x
  let a := d.isSome
  let exam := a && n.examinationNoticeBothRecipients.isSome

  List.flatten
    [[[ok (d.any (·.inquiryMayBegin))],
      [ok (a && n.officialRecordedBelief)],
      [ok (a && x.validInquiryContents)],
      [ok (a && n.officialRecordedBelief)],
      [ok (a && x.concern == .status)],
      [ok (a && x.concern != .status)]],
     List.replicate 8 [ok (a && x.validInquiryContents)],
     [[day (d.bind (·.firstExamination))],
      [ok (a && x.evidence == .churchRecords && x.recordsNecessaryForTax)],
      [ok (a && x.evidence == .religiousActivities && x.activityNecessaryForStatus)],
      [day (d.bind (·.firstExamination))],
      [day (d.bind (·.firstExamination))],
      [ok (a && n.conferenceRequestedBeforeExam && n.reasonableOpportunity)]],
     List.replicate 5 [ok (exam && x.validExamContents)],
     [[day (d.map (·.firstNotice))],
      [day (d.bind (·.counselObjectionThrough))],
      [ok (x.additionalMaterial && (d.bind (·.firstExamination)).isSome)],
      [day (if exam then d.map (·.finishBy) else none)],
      [day (if exam then none else d.map (·.finishBy))],
      [day (d.map (·.finishBy))],
      [day (d.map (·.finishBy))],
      [countIf a x.churchSuitDays],
      [countIf a x.summonsSuitDays],
      [countIf a x.orderDays],
      [countIf a (min x.requestDaysPastTwenty x.requestSixMonthCap)],
      [countIf a x.agreedDays]],
     List.replicate 4 [ok (a && x.concern == .status && x.counselWrittenComplianceAndApproval)],
     List.replicate 3 [ok (a && x.counselWrittenComplianceAndApproval)],
     [[countIf (exam && x.concern == .status && !x.nonexemptInRecentThree) 3],
      [countIf (exam && x.concern == .status && x.nonexemptInRecentThree) 6],
      [countIf (exam && x.concern == .unrelated) 6],
      [ok (d.any (·.withinPeriod))],
      [traceIf (d.any (·.stay)) "Summons enforcement stayed without extending period"],
      [ok (a && !x.substantialNotice)],
      [ok (a && !x.substantialConference)],
      [ok (a && x.approvalRequired && !x.counselWrittenComplianceAndApproval)],
      [traceIf (d.any (·.stay)) "Summons enforcement stayed without extending period"],
      [traceIf a "Exclusive enforcement remedy"],
      [day (d.bind (·.nextUnrestricted))],
      [ok (a && x.prior.any (·.imposedChange))],
      [ok (a && x.prior.any (·.imposedChange))],
      [day (d.bind (·.nextUnrestricted))],
      [day (d.bind (·.nextUnrestricted))],
      [checkIf a "Final agent report disclosure"],
      [ok a],
      [ok a],
      [ok x.churchClaim],
      [ok x.association],
      [ok a],
      [ok (a && x.concern == .status)],
      [ok (a && x.concern != .status)],
      [ok exam],
      [ok (a && x.evidence == .churchRecords && x.recordsNecessaryForTax)],
      [ok (a && x.evidence == .religiousActivities && x.activityNecessaryForStatus)],
      [ok (a && x.evidence == .churchRecords && x.recordsNecessaryForTax)],
      [ok (a && (x.evidence == .summons7609 || x.evidence == .governmentRecords))],
      [ok (a && x.evidence == .summons7609)],
      [ok (a && x.evidence == .governmentRecords)],
      [dateIf a n.validInquiryNotice],
      [day (if a then n.examinationNoticeBothRecipients else none)],
      [ok (a && n.officialRecordedBelief)],
      [ok (x.exception != .none)],
      [ok (x.exception == .criminal)],
      [ok (x.exception == .thirdPerson)],
      [ok (x.exception == .jeopardy)],
      [ok (x.exception == .willful)],
      [ok (x.exception == .knowingNonfiling)]]]

def softwareDutiesRows (x : SoftwareAccess) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let s := x.request
  let d := Examination.restriction s
  let h := d.examinationCustodyProtections

  List.flatten
    [[[ok (s.requestedTaxRelatedSource || d.retainsSafeguards)],
      [traceIf d.sourceDemandBarHere "Restricted"],
      [ok d.retainsSafeguards],
      [ok (Examination.identifiedAndNeeded s)]],
     List.replicate 3 [ok (s.booksAndExecutableEitherInsufficient || d.deemedIdentificationAndEvidenceTests)],
     [[ok (s.identifiedPartWithSpecificity || d.deemedIdentificationAndEvidenceTests)],
      [ok s.needFoundToOutweighUnauthorizedDisclosureRisk],
      [ok (Examination.independentException s)],
      [ok s.specifiedOffenseInquiry],
      [ok s.developedOrAcquiredForTaxpayerOrRelatedInternalUse],
      [ok s.specifiedOwnerCommunications],
      [ok s.requiredByAnotherCoveredProvision],
      [ok d.deemedIdentificationAndEvidenceTests],
      [ok s.foundInfeasibleWithoutExecutableAndData],
      [ok s.formalRequestsToTaxpayerAndOwner],
      [countIf (s.daysSinceRequests > 180 && !s.suppliedWithin180) s.daysSinceRequests],
      [traceIf d.requestedJudicialHearingRequired "Judicial hearing"],
      [checkIf x.courtEnforcement "Protective order"],
      [traceIf h "Use and confidentiality safeguards"],
      [traceIf h "Use and confidentiality safeguards"],
      [traceIf h "Advance access list"],
      [traceIf h "Secure place", ok (h && taxSourceClass x && !x.ownerOrCourtPermitsRemoval)],
      [traceIf h "Use and confidentiality safeguards"]],
     List.replicate 3 [traceIf (h && x.endOfUse) "Return and certification"],
     [[traceIf h "Use and confidentiality safeguards"],
      [traceIf (h && x.externalPersonnel) "Written agreement"],
      [traceIf (h && x.externalPersonnel) "Written agreement"],
      [countIf (h && x.externalPersonnel) 2],
      [traceIf h "Use and confidentiality safeguards"],
      [ok (h && (x.externalPersonnel || (taxSourceClass x && !x.ownerOrCourtPermitsRemoval)))],
      [ok (x.materials != .other)],
      [ok (x.materials != .other)],
      [ok (taxSourceClass x)],
      [ok (x.materials == .code)],
      [ok (x.materials == .notes)],
      [ok (x.materials == .communications)],
      [ok (x.materials == .executable || x.materials == .manual)],
      [ok (x.materials == .executable)],
      [ok (x.materials == .manual)],
      [ok x.developer],
      [ok x.related267Or707b],
      [ok s.requestedTaxRelatedSource]]]

inductive ProtectedReviewsQuestion where
  | churchLimit (facts : ChurchProcess)
  | softwareDuties (facts : SoftwareAccess)
  deriving Repr, ToJson, FromJson

def protectedReviewsPlan : ProtectedReviewsQuestion → Plan TradeEffect
  | .churchLimit x => ⟨"US:7611",churchLimitRows x⟩
  | .softwareDuties x => ⟨"US:7612",softwareDutiesRows x⟩

abbrev protectedReviewsRule := readPlan protectedReviewsPlan
theorem protectedReviews_cases (k : String) (x : ProtectedReviewsQuestion) (v : Judgments TradeEffect) :
    resolve (protectedReviewsRule k) x = some v ↔ permits (protectedReviewsRule k) x v :=
  prescribed_effect _ _ _

def protectedReviewsAnswer (x : ProtectedReviewsQuestion) :=
  some (match x with
    | .churchLimit q => churchLimitValue q
    | .softwareDuties q => softwareDutiesValue q)

def protectedReviewsCalcRule (k : String) (x : ProtectedReviewsQuestion) : Option (Resolution ReviewControl) := do
  let ok : Bool := match x with
    | .churchLimit _ => k == "US:7611"
    | .softwareDuties _ => k == "US:7612"
  guard ok
  let r ← protectedReviewsAnswer x
  return .onlyWhen true r r

theorem protectedReviewsCalc_exact (k : String) (x : ProtectedReviewsQuestion) (r : ReviewControl) :
    resolve (protectedReviewsCalcRule k) x = some r ↔ permits (protectedReviewsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
