import TaxLaw.AuditCommunicationRights
import TaxLaw.AgencyInquiryScope
import TaxLaw.ExciseReimbursement
import TaxLaw.ExciseWelfareRelease
import TaxLaw.ExciseFilingAuthority

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure RetailRights where
  assessmentOrCollection : Bool
  educationOrLegalClarity : Bool
  proceedingBetweenBoardAndTaxpayer : Bool
  evidenceRelevantToLiability : Bool
  deriving Repr, ToJson, FromJson
def harrisIntentRows (src : String) (x : RetailRights) : Plan Effect :=
  ⟨src,[directRow x.assessmentOrCollection "Protect taxpayer rights, privacy and property against oppression.",
    directRow x.educationOrLegalClarity "Promote voluntary compliance through clear laws and public instruction.",
    directRow x.proceedingBetweenBoardAndTaxpayer "Seek correct liability." ++
      directRow (x.proceedingBetweenBoardAndTaxpayer && x.evidenceRelevantToLiability)
        "Board may inquire and must allow every opportunity to present this information."]⟩
def retailEducationRows (src : String) (p : Education) : Plan Effect :=
  let g := fun b => directRow b "Include this group."
  let step := directRow true
  ⟨src,[step "Board develops and implements education and information for at least these groups.",
    g p.newlyRegistered,g p.namedInAnnualReport,g p.auditOrComplianceStaff,
    step "Include all listed methods.",
    step "Mail or effectively contact taxpayer groups with simple explanations of likely common errors.",
    step "Write new registrants about permit and registration duties and common errors in their industries.",
    step "Join federal, state and local small-business seminars and similar programs.",
    step "Revise existing material to explain common nonconformance simply.",
    step "Continue staff education on new legislation, recurrent errors and inconsistent administration.",
    directRow (publicFace p) "Member or Controller identification by voice, picture or name in electronic media prohibited."]⟩
def salesRecommendations : List ReportItem := [.legalChanges,.training,.communications]
def retailReviewComplete (p : AnnualPackage) := completeInquiry p && includesAll p salesRecommendations
def retailReportRows (src : String) (p : AnnualPackage) : Plan Effect :=
  let need (k : ReportItem) := directRow (!p.contents.contains k)
  ⟨src,[directRow true "Systematically identify recurring noncompliance annually. Include findings in Government Code §15616 report." ++
      directRow (retailReviewComplete p) "Audit review, hearing and recommendation categories complete.",
    directRow (!completeInquiry p) "Both inquiries required.",
    directRow (!completeSample p) "Compile and analyze audit samples covering all six fields.",
    need .provision "Include violated rule.",need .amount "Include amount.",need .industry "Include industry.",
    need .years "Include number of years audited.",need .assistance "Include use of professional tax preparation.",
    need .filings "Include whether sales and use tax returns were filed.",
    directRow (hearingsNeeded 1 true p.hearings > 0) "Hold annual full-board hearing for industry and individual proposals on this law.",
    directRow (!includesAll p salesRecommendations) "Complete recommendations for compliance and uniform administration.",
    need .legalChanges "Recommend legislative or regulatory changes.",need .training "Improve staff training.",
    need .communications "Improve taxpayer communication and education."]⟩

structure ProtestBeforeBoardOfficer where
  heldAt : Nat
  reasonableTime : Bool
  boardOfficeConvenientToTaxpayer : Bool
  recordingNoticeAt : Option Nat
  recorded : Bool
  entitledToCopy : Bool
  representationNoticeAt : Option Nat
  deriving Repr, ToJson, FromJson
def retailProtestInterview (p : ProtestBeforeBoardOfficer) : Interview :=
  ⟨.other,p.heldAt,p.reasonableTime,true,p.boardOfficeConvenientToTaxpayer,false,p.recordingNoticeAt,
   p.recorded,p.entitledToCopy,p.representationNoticeAt⟩
def retailProtestRows (src : String) (p : ProtestBeforeBoardOfficer) : Plan Effect :=
  let t := retailProtestInterview p
  ⟨src,[directRow (!meetingSatisfies false t) "Procedural protection missing in protest hearing before board officer.",
    directRow (!locationComplies false t) "Provide reasonable time and convenient board office.",
    directRow (canRecord t) "Recording permitted." ++ directRow t.recorded "Taxpayer entitled to a copy." ++
      directRow (t.recorded && !canRecord t) "Recording lacked required protection.",
    directRow (!(atConference t t.representationNoticeAt)) "Give prior notice of the right to an attorney, accountant or other designated agent."]⟩
def retailReviewYear : AnnualPackage :=
  ⟨2025,none,true,[⟨true,true,true,true⟩],auditFields ++ salesRecommendations⟩
def earlyRetailFees : HearingCosts :=
  {dividedHearing with
    clockDate := ⟨1997,3,1⟩, finalDecision := ⟨1998,12,31⟩,claimFiled := ⟨1999,1,1⟩,
    expenses := [⟨⟨1998,3,1⟩,true,true,false,600,600⟩],publicFrom := some ⟨1999,4,1⟩,effective := some ⟨1999,4,11⟩}
theorem sales_report_and_earliest_reimbursement :
    retailReviewComplete retailReviewYear = true ∧
    retailReviewComplete {retailReviewYear with hearings := [⟨true,false,true,true⟩]} = false ∧
    SharedRemedies.costs (feeOperativeDate "7091" false) (feeEvidence false false earlyRetailFees) = some 600 ∧
    hearingFee false false earlyRetailFees = none ∧ publicationMet earlyRetailFees = true := by decide +kernel
end TaxLaw.StateProcedureLaw
