import TaxLaw.CheckCaliforniaAuditWork

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

/-- Minimum elements. A program is free to add groups or material. -/
inductive EducationElement where
  | developedAndImplemented | directedAtNewRegistrants | directedAtReportedPayerOrIndustryGroups
  | directedAtAuditAndComplianceStaff | consultRightsAdvocate
  | identifyConfusingFormsProcessesRulesOrLawsCausingErrors | actOnThemIncludingRemedialLegislation
  | simpleWrittenExplanationOfNewRegistrantsDuties
  | permitOrUseRegistrantDutiesAndCommonIndustryProblemsInWriting
  | mailOrEffectiveContactExplainingMostCommonLikelyNoncomplianceSimply
  | explainMostCommonErrorsAndPreventionOrCorrectionToReportedGroupsSimply
  | federalStateLocalSeminarsAndSimilarPrograms
  | federalStateLocalSmallBusinessSeminarsAndSimilarPrograms
  | stateLocalSmallBusinessSeminarsAndSimilarPrograms
  | updateMaterialsOnCommonNoncomplianceInSimpleTerms | reviseMaterialsOnMostCommonErrorsAndPreventionOrCorrectionInSimpleTerms
  | trainAuditAndComplianceOnNewLawRecurringErrorsAndInconsistentAdministration
  | trainAuditorsOnNewLawToReduceErrorsAndInconsistentAdministration
  deriving Repr, DecidableEq, ToJson, FromJson

def curriculum (p : Account) : List EducationElement :=
  [.developedAndImplemented,.directedAtAuditAndComplianceStaff] ++
  if p == .income then
    [.consultRightsAdvocate,.directedAtReportedPayerOrIndustryGroups,
      .identifyConfusingFormsProcessesRulesOrLawsCausingErrors,.actOnThemIncludingRemedialLegislation,
      .explainMostCommonErrorsAndPreventionOrCorrectionToReportedGroupsSimply,
      .stateLocalSmallBusinessSeminarsAndSimilarPrograms,.reviseMaterialsOnMostCommonErrorsAndPreventionOrCorrectionInSimpleTerms,
      .trainAuditorsOnNewLawToReduceErrorsAndInconsistentAdministration]
  else
    [.directedAtNewRegistrants,.updateMaterialsOnCommonNoncomplianceInSimpleTerms,
      .trainAuditAndComplianceOnNewLawRecurringErrorsAndInconsistentAdministration] ++
    if p == .sales then
      [.directedAtReportedPayerOrIndustryGroups,.permitOrUseRegistrantDutiesAndCommonIndustryProblemsInWriting,
        .mailOrEffectiveContactExplainingMostCommonLikelyNoncomplianceSimply,
        .federalStateLocalSmallBusinessSeminarsAndSimilarPrograms]
    else [.simpleWrittenExplanationOfNewRegistrantsDuties,.federalStateLocalSeminarsAndSimilarPrograms]

structure EducationProgram where
  account : Account
  targetGroupIds : List Nat
  contactedWithRequiredExplanation : List Nat
  completed : List EducationElement
  depictsVoiceImageOrNameOfBoardMemberOrControllerInElectronicMedia : Bool
  deriving Repr, ToJson, FromJson

structure EducationResponse where
  requiredElements : List EducationElement
  minimumProgramComplete : Bool
  mediaViolatesRepresentationBan : Bool
  deriving Repr, DecidableEq, ToJson

def educationRun (p : Account) (x : EducationProgram) : Outcome EducationResponse :=
  ordinaryWhen (p == x.account)
    ⟨curriculum p,includesAll x.completed (curriculum p) &&
       ((p != .income && p != .sales) || includesAll x.contactedWithRequiredExplanation x.targetGroupIds),
     x.depictsVoiceImageOrNameOfBoardMemberOrControllerInElectronicMedia && p != .income && p != .emergencyPhone⟩

def educationLaw (p : Account) (x : EducationProgram) : Outcome EducationResponse → Prop :=
  effectLaw (x.account = p) fun r =>
    r.requiredElements = curriculum p ∧
    (r.minimumProgramComplete ↔ (∀ a ∈ r.requiredElements, a ∈ x.completed) ∧
       (p ∈ [Account.income,.sales] → ∀ g ∈ x.targetGroupIds, g ∈ x.contactedWithRequiredExplanation)) ∧
    (r.mediaViolatesRepresentationBan ↔ p ∉ [Account.emergencyPhone,.income] ∧
       x.depictsVoiceImageOrNameOfBoardMemberOrControllerInElectronicMedia)

theorem education_agrees (p : Account) (x : EducationProgram) (y : Outcome EducationResponse) :
    educationRun p x = y ↔ educationLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,c⟩
    rw [EducationResponse.mk.injEq,bool_equivalence _ b,bool_equivalence _ c]
    simp [includesAll_iff]; grind

def education (p : Account) : Rule :=
  rule (educationLaw p) (educationRun p) (education_agrees p) ⟨p,[1,2],[1,2],curriculum p,true⟩

inductive ComplianceElement where
  | identifyRecurrentNoncomplianceAnnually | compileAndAnalyzeAuditSamples
  | violatedStatuteOrRegulation | amountOfTax | businessOrIndustry | yearsAudited | professionalReturnPreparation
  | filingOfPersonalIncomeBankOrCorporationReturns | filingOfSalesAndUseReturns
  | recommendStatutoryOrRegulatoryChanges | recommendStaffTraining
  | recommendBetterCommunicationAndEducation | recommendEnforcementImprovements
  | summarize21004cReliefCasesErrorsDelaysAndSystemicRemedies
  deriving Repr, DecidableEq, ToJson, FromJson

def complianceElements (p : Account) : List ComplianceElement :=
  if p == .income || p == .sales then
    [.identifyRecurrentNoncomplianceAnnually,.compileAndAnalyzeAuditSamples,.violatedStatuteOrRegulation,
      .amountOfTax,.businessOrIndustry,.yearsAudited,.professionalReturnPreparation,
      .recommendStatutoryOrRegulatoryChanges,.recommendStaffTraining,.recommendBetterCommunicationAndEducation] ++
    if p == .income then
      [.filingOfPersonalIncomeBankOrCorporationReturns,.recommendEnforcementImprovements,
       .summarize21004cReliefCasesErrorsDelaysAndSystemicRemedies]
    else [.filingOfSalesAndUseReturns]
  else []

structure PublicHearing where
  partOfAnnualIdentificationProcess : Bool
  beforeFullBoardOrStatutorySuccessor : Bool
  industryRepresentativesMayPresent : Bool
  individualPayersMayPresent : Bool
  /-- Program-law changes advancing voluntary compliance and relations,
      or, for income and sales, the relevant legislative findings. -/
  programLawProposalsAllowed : Bool
  deriving Repr, ToJson, FromJson

structure AnnualRecord where
  account : Account
  hearingsThisYear : List PublicHearing
  identifiedAnalyzedAndReported : List ComplianceElement
  deriving Repr, ToJson, FromJson

def qualifyingForum (p : Account) (h : PublicHearing) : Bool :=
  ((p != .sales && p != .income) || h.partOfAnnualIdentificationProcess) &&
   (p == .emergencyPhone || h.beforeFullBoardOrStatutorySuccessor) &&
    h.industryRepresentativesMayPresent && h.individualPayersMayPresent && h.programLawProposalsAllowed

def creditedHearings (p : Account) : List PublicHearing → Nat → Prop
  | [], n => n = 0
  | h :: tail, n =>
    let publicMeeting := (p ∈ [Account.income,.sales] → h.partOfAnnualIdentificationProcess) ∧
      h.programLawProposalsAllowed ∧ h.individualPayersMayPresent ∧
      h.industryRepresentativesMayPresent ∧ (h.beforeFullBoardOrStatutorySuccessor ∨ p = .emergencyPhone)
    (publicMeeting ∧ 1 ≤ n ∧ creditedHearings p tail (n-1)) ∨ (¬publicMeeting ∧ creditedHearings p tail n)

theorem hearing_count_agrees (p : Account) (hs : List PublicHearing) (n : Nat) :
    (hs.filter (qualifyingForum p)).length = n ↔ creditedHearings p hs n := by
  induction hs generalizing n with
  | nil => simp [creditedHearings,eq_comm]
  | cons h tail ih =>
    cases b : qualifyingForum p h <;> simp [creditedHearings,← ih,b] <;> simp [qualifyingForum] at b <;> grind

inductive ComplianceReport where
  | annualReportUnderGovernment15616 | toLegislatureByJanuary15Annually | noReportDirectedHere
  deriving Repr, DecidableEq, ToJson

structure PublicReview where
  minimumAnnualHearings : Nat
  moreQualifyingHearingsRequired : Nat
  report : ComplianceReport
  minimumSubstantiveElements : List ComplianceElement
  substantiveElementsComplete : Bool
  deriving Repr, DecidableEq, ToJson

def publicReviewRun (p : Account) (x : AnnualRecord) : Outcome PublicReview :=
  let needed := if p == .cigarettes then 2 else 1
  ordinaryWhen (p == x.account)
    ⟨needed,needed-(x.hearingsThisYear.filter (qualifyingForum p)).length,
      if p == .sales then .annualReportUnderGovernment15616 else
      if p == .income then .toLegislatureByJanuary15Annually else .noReportDirectedHere,
      complianceElements p,includesAll x.identifiedAnalyzedAndReported (complianceElements p)⟩

def publicReviewLaw (p : Account) (x : AnnualRecord) : Outcome PublicReview → Prop :=
  effectLaw (x.account = p) fun r =>
    r.minimumAnnualHearings = (if p = .cigarettes then 2 else 1) ∧
    (∃ n, creditedHearings p x.hearingsThisYear n ∧
      r.moreQualifyingHearingsRequired + min n r.minimumAnnualHearings = r.minimumAnnualHearings) ∧
    (r.report = if p = .income then .toLegislatureByJanuary15Annually else
        if p = .sales then .annualReportUnderGovernment15616 else .noReportDirectedHere) ∧
    r.minimumSubstantiveElements = complianceElements p ∧
    (r.substantiveElementsComplete ↔ ∀ c ∈ r.minimumSubstantiveElements, c ∈ x.identifiedAnalyzedAndReported)

theorem publicReview_agrees (p : Account) (x : AnnualRecord) (y : Outcome PublicReview) :
    publicReviewRun p x = y ↔ publicReviewLaw p x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,c,d,e⟩
    rw [PublicReview.mk.injEq,bool_equivalence _ e]
    simp [← hearing_count_agrees,includesAll_iff]; grind

def annualExample (p : Account) : AnnualRecord :=
  ⟨p,[⟨true,true,true,true,true⟩,⟨true,true,true,false,true⟩],[]⟩

def publicReview (p : Account) : Rule :=
  rule (publicReviewLaw p) (publicReviewRun p) (publicReview_agrees p) (annualExample p)

theorem industry_only_meeting_insufficient :
    publicReviewRun .cigarettes (annualExample .cigarettes) = .ordinary ⟨2,1,.noReportDirectedHere,[],true⟩ ∧
    publicReviewRun .alcohol (annualExample .alcohol) = .ordinary ⟨1,0,.noReportDirectedHere,[],true⟩ ∧
    educationRun .emergencyPhone ⟨.emergencyPhone,[],[],[],true⟩ =
      .ordinary ⟨curriculum .emergencyPhone,false,false⟩ := by decide +kernel

theorem every_reported_group_and_related_hearings :
    educationRun .sales ⟨.sales,[1,2],[1],curriculum .sales,false⟩ =
      .ordinary ⟨curriculum .sales,false,false⟩ ∧
    ¬qualifyingForum .income ⟨false,true,true,true,true⟩ ∧
    ¬qualifyingForum .sales ⟨false,true,true,true,true⟩ := by decide +kernel

end TaxLaw.CheckCalifornia
