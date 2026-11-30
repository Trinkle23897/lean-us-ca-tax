import TaxLaw.MarketEntries
import TaxLaw.ThirdPartySummons

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive TaxRecordHolder where
  | bank | consumer | credit | broker | attorney | accountant | barter | regulatedFund | enrolledAgent | software | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive JusticeStatus where
  | none | recommended | disclosureRequest | declined | grandJuryDeclined | grandJuryClosed | finalResolution | disclosureDeclined
  deriving Repr, DecidableEq, ToJson, FromJson

structure SummonsCase where
  document : Examination.RequiredRecords
  contacts : Option Examination.Inquiry
  holder : TaxRecordHolder
  relevantAndAuthorized : Bool := true
  softwareMaterials : Bool := false
  referralSameMatter : JusticeStatus := .none
  likelihoodUnreportedIncome : Bool := false
  outsideExpertSoleEvaluation : Bool := false
  questionerIRSOrCounsel : Bool := false
  properDistrict : Bool := false
  failureAndApplication : Bool := false
  -- Court findings for §7609(f) and (g).
  ascertainableGroup : Bool := false
  reasonableBasis : Bool := false
  otherwiseUnavailable : Bool := false
  narrowlyTailored : Bool := false
  noNoticeOrder : Bool := false
  pendingEnforcementByTaxpayer : Option California.Date := none
  finalResolution : Option California.Date := none
  noActionBySubject : Bool := true
  validCertificateOrOrderReliedOn : Bool := false
  appearanceFeeAndMileage : Nat := 0
  allowedRecordCost : Nat := 0
  subjectOwnsRecords : Bool := false
  subjectOrActingForSubject : Bool := false
  deriving Repr, ToJson, FromJson
def isRecordHolder (x : SummonsCase) :=
  x.holder != .other && (x.holder != .software || x.softwareMaterials)
def referralBars (x : SummonsCase) :=
  match x.referralSameMatter with
  | .none => x.document.DOJReferralEffectiveForPersonChapterAndPeriod
  | .recommended | .disclosureRequest => true
  | _ => false
def noticeWaiver (x : SummonsCase) :=
  match x.document.noticeException with
  | some .unidentifiedUnderF =>
    x.ascertainableGroup && x.reasonableBasis && x.otherwiseUnavailable && x.narrowlyTailored
  | some .courtUnderG => x.noNoticeOrder
  | some .criminalInvestigatorNonRecordkeeper => !isRecordHolder x
  | _ => true
def summonedDocument (x : SummonsCase) :=
  { x.document with
    thirdPartyRecordKeeper := isRecordHolder x, DOJReferralEffectiveForPersonChapterAndPeriod := referralBars x,
    noticeException := if noticeWaiver x then x.document.noticeException else none }
def costOfRecord (x : SummonsCase) :=
  if x.subjectOwnsRecords || x.subjectOrActingForSubject then 0 else x.allowedRecordCost
def enforcingStay (x : SummonsCase) :=
  let noChallenge := x.noActionBySubject && x.pendingEnforcementByTaxpayer.isNone
  let start := if noChallenge then some (Procedure.months x.document.delivered 6)
    else x.pendingEnforcementByTaxpayer
  start.filter (fun t => x.finalResolution.all (fun e => e.stamp ≥ t.stamp))
structure SummonsMeasures where
  legalIssues : Examination.SummonsResult
  priorContactTest : Option Examination.Contacts
  issue : Bool
  beginEnforcement : Bool
  hearingAgainstDefaulter : Bool
  examineNow : Bool
  economicInquiryPermitted : Bool
  mayShareWithExpert : Bool
  mayQuestionUnderOath : Bool
  feesAndCosts : Nat
  suspensionStart : Option California.Date
  suspensionEnd : Option California.Date
  notifyUnidentified : Bool
  civilImmunity : Bool
  deriving Repr, DecidableEq, ToJson
def summonsMeasures (x : SummonsCase) : Option SummonsMeasures := do
  let q := summonedDocument x
  let z ← (Examination.enforce q).toOption
  let contacts := x.contacts.bind (fun c => (Examination.contacts c).toOption)
  let issued := x.relevantAndAuthorized && !z.issuanceBarDuringReferral &&
    (x.document.noticeException != some .unidentifiedUnderF || noticeWaiver x)
  let compulsory := issued && z.ordinaryService && x.properDistrict
  let inspect := issued && z.ordinaryService && z.satisfiesAppearanceRequirements &&
    (!z.thirdNoticeRequired || (z.noticeTimelyHere == some true && z.earlyOrPetitionBarToExamination == some false))
  let covered := q.noticeException.isNone || q.noticeException == some .unidentifiedUnderF ||
    q.noticeException == some .courtUnderG
  let first := if covered && issued && z.ordinaryService then enforcingStay x else none
  return ⟨z,contacts,issued,compulsory,compulsory && x.failureAndApplication,inspect,
    x.likelihoodUnreportedIncome,x.outsideExpertSoleEvaluation,x.questionerIRSOrCounsel,
    if x.relevantAndAuthorized then x.appearanceFeeAndMileage+costOfRecord x else 0,
    first,if first.isSome then x.finalResolution else none,
    q.noticeException == some .unidentifiedUnderF && x.noActionBySubject && first.isSome,
    covered && x.validCertificateOrOrderReliedOn⟩
def bankRecipient (n : Nat) : SummonsCase :=
  {document := Examination.hearingAt n,contacts := some (Examination.reached 46 0),holder := .bank,
   appearanceFeeAndMileage := 80,allowedRecordCost := 200,finalResolution := some ⟨2025,5,9⟩}
theorem records_day_after_twenty_three :
    (summonsMeasures (bankRecipient 23)).any (·.examineNow) = false ∧
    (summonsMeasures (bankRecipient 24)).any (·.examineNow) = true := by decide +kernel
theorem software_holder_requires_materials :
    isRecordHolder {bankRecipient 23 with holder := .software} = false ∧
    isRecordHolder {bankRecipient 23 with holder := .software, softwareMaterials := true} = true :=
  by decide +kernel

def revenueExaminationRows (x : SummonsCase) : TradeRows :=
  let v := summonsMeasures x
  let ok (b : Bool) := traceIf b "Applicable"
  let n := (v.bind (·.priorContactTest)).map (·.irs)
  let issued := v.any (·.issue)
  let stage (s : JusticeStatus) := ok (x.referralSameMatter == s)

  List.flatten
    [[[ok x.relevantAndAuthorized],
      [ok x.relevantAndAuthorized],
      [ok issued],
      [ok x.questionerIRSOrCounsel],
      [traceIf x.relevantAndAuthorized "Includes revenue offenses"],
      [ok (n.any (·.advanceNoticeRequired))],
      [ok (n.any (·.compliantOrdinaryNotice))],
      [ok (n.any (·.compliantOrdinaryNotice))],
      [ok (x.contacts.any (·.us.gaveNoticeOfIntentionAndHadIntent))],
      [ok (n.any (·.periodicFederalRecord))],
      [ok (n.any (·.excludedCompletely))],
      [ok (x.contacts.any (·.us.event.authorized))],
      [ok (x.contacts.any (·.us.event.agencyDeterminedGoodCauseJeopardyOrReprisal))],
      [ok (x.contacts.any (·.us.event.pendingCriminalInquiry))]],
     List.replicate 3 [ok (referralBars x)],
     [[stage .recommended],
      [stage .disclosureRequest],
      [ok (!referralBars x)],
      [ok ([JusticeStatus.declined,.grandJuryDeclined,.grandJuryClosed].contains x.referralSameMatter)],
      [stage .declined],
      [stage .grandJuryDeclined],
      [stage .grandJuryClosed],
      [stage .finalResolution],
      [stage .disclosureDeclined],
      [traceIf true "Apply separately by period, taxable event and chapter"],
      [ok x.likelihoodUnreportedIncome],
      [ok x.outsideExpertSoleEvaluation, ok x.questionerIRSOrCounsel]]]

def noticeServiceRows (x : SummonsCase) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let q := summonedDocument x

  [[ok q.serviceByAttestedHandOrAbode],
   [ok (q.registeredOrCertifiedToLastKnown && isRecordHolder x)],
   [ok (isRecordHolder x)],
   [ok (x.holder == .bank && isRecordHolder x)],
   [ok (x.holder == .consumer && isRecordHolder x)],
   [ok (x.holder == .credit && isRecordHolder x)],
   [ok (x.holder == .broker && isRecordHolder x)],
   [ok (x.holder == .attorney && isRecordHolder x)],
   [ok (x.holder == .accountant && isRecordHolder x)],
   [ok (x.holder == .barter && isRecordHolder x)],
   [ok (x.holder == .regulatedFund && isRecordHolder x)],
   [ok (x.holder == .enrolledAgent && isRecordHolder x)],
   [ok (x.holder == .software && isRecordHolder x)],
   [ok (x.holder == .software && x.softwareMaterials)]]

def enforceDocumentRows (x : SummonsCase) : TradeRows :=
  let v := summonsMeasures x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.any (·.beginEnforcement))],
   [ok (v.any (·.hearingAgainstDefaulter))],
   [checkIf true "7402"],
   [checkIf true "7210"]]

def examinationHourRows (x : SummonsCase) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let q := summonedDocument x

  [[dateIf true (California.Statute.plusDays 10 q.summons), ok (Examination.appearance q)],
   [ok (q.previouslyInspectedYear && q.additionalRequestedOrWrittenNeedAfterInvestigation)],
   [checkIf true "§7611"]]

def soughtRecordsRows (x : SummonsCase) : TradeRows :=
  let v := summonsMeasures x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let q := summonedDocument x
  let z := Examination.summoned q
  let issued := v.any (·.issue)
  let exc (k : Examination.ExceptionHere) := ok (q.noticeException == some k)

  [[ok z.thirdNoticeRequired, ok (z.noticeTimelyHere == some true)],
   [day q.noticeWithCopyRightsAndProperMethod],
   [checkIf issued "Identify records and relevant person"],
   [traceIf z.thirdNoticeRequired "May intervene"],
   [day z.nominalLastToSeekQuash],
   [ok z.completedContestInTime],
   [traceIf q.petitionToQuash.isSome "Summoned person may intervene and is bound"],
   [ok issued],
   [ok q.noticeException.isSome],
   [exc .taxpayerOrOfficerEmployee],
   [exc .recordExistence],
   [exc .accountIdentityAlone],
   [ok (q.noticeException == some .collectionAssessmentOrJudgment || q.noticeException == some .collectionTransfereeFiduciary)],
   [exc .collectionAssessmentOrJudgment],
   [exc .collectionTransfereeFiduciary],
   [exc .criminalInvestigatorNonRecordkeeper],
   [exc .criminalInvestigatorNonRecordkeeper],
   [ok (q.noticeException == some .unidentifiedUnderF || q.noticeException == some .courtUnderG)],
   [checkIf true "All recorded materials"],
   [ok (v.any (·.examineNow))],
   [day (q.noticeWithCopyRightsAndProperMethod.map (California.Statute.plusDays 24))],
   [ok (z.completedContestInTime && !q.judicialPermissionOrComplainantConsent)],
   [day x.pendingEnforcementByTaxpayer],
   [day (v.bind (·.suspensionStart))],
   [day (v.bind (·.suspensionStart))],
   [day (v.bind (·.suspensionEnd))],
   [exc .unidentifiedUnderF],
   [ok x.ascertainableGroup],
   [ok x.reasonableBasis],
   [ok x.otherwiseUnavailable],
   [ok x.narrowlyTailored],
   [exc .courtUnderG],
   [ok x.properDistrict],
   [checkIf x.noNoticeOrder "Ex parte petition and affidavits"],
   [traceIf z.ordinaryService "Assemble records"],
   [ok x.validCertificateOrOrderReliedOn],
   [ok (v.any (·.civilImmunity))],
   [ok (v.any (·.notifyUnidentified))],
   [checkIf true "Other means of obtaining information preserved"]]

def witnessCostsIRSRows (x : SummonsCase) : TradeRows :=
  let v := summonsMeasures x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true ((v.map (·.feesAndCosts)).getD 0)],
   [val x.relevantAndAuthorized x.appearanceFeeAndMileage],
   [val x.relevantAndAuthorized (costOfRecord x)],
   [ok (x.subjectOwnsRecords || x.subjectOrActingForSubject)],
   [ok x.subjectOwnsRecords],
   [ok x.subjectOrActingForSubject],
   [checkIf true "§§6420, 6421, 6427, 7602"]]

def summonsTimingCalcRule (k : String) (x : SummonsCase) : Option (Resolution SummonsMeasures) := do
  guard (["US:7602","US:7603","US:7604","US:7605","US:7609","US:7610"].contains k)
  let r ← summonsMeasures x
  return .onlyWhen true r r

theorem summonsTimingCalc_exact (k : String) (x : SummonsCase) (r : SummonsMeasures) :
    resolve (summonsTimingCalcRule k) x = some r ↔ permits (summonsTimingCalcRule k) x r :=
  prescribed_effect _ _ _

inductive SummonsTimingQuestion where
  | revenueExamination (facts : SummonsCase)
  | noticeService (facts : SummonsCase)
  | enforceDocument (facts : SummonsCase)
  | examinationHour (facts : SummonsCase)
  | soughtRecords (facts : SummonsCase)
  | witnessCostsIRS (facts : SummonsCase)
  deriving Repr, ToJson, FromJson

def summonsTimingPlan : SummonsTimingQuestion → Plan TradeEffect
  | .revenueExamination x => ⟨"US:7602",revenueExaminationRows x⟩
  | .noticeService x => ⟨"US:7603",noticeServiceRows x⟩
  | .enforceDocument x => ⟨"US:7604",enforceDocumentRows x⟩
  | .examinationHour x => ⟨"US:7605",examinationHourRows x⟩
  | .soughtRecords x => ⟨"US:7609",soughtRecordsRows x⟩
  | .witnessCostsIRS x => ⟨"US:7610",witnessCostsIRSRows x⟩

abbrev summonsTimingRule := readPlan summonsTimingPlan
theorem summonsTiming_cases (k : String) (x : SummonsTimingQuestion) (v : Judgments TradeEffect) :
    resolve (summonsTimingRule k) x = some v ↔ permits (summonsTimingRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
