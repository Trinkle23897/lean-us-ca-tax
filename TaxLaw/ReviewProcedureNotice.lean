import TaxLaw.ReviewProcedureCommon
import TaxLaw.EarnedIncomeCreditNotices
import TaxLaw.ManufacturedHomeAdministration

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw
open California (Date)

def firstNotice2029 (q : AidCommunications) : Findings :=
  let active := notifiedWorker q.audience && aidVersionActive true q.audience.noticeDay
  let prompt := q.summaryGivenToAnyEmployee.any (fun d =>
    q.first.any (fun n => aidVersionActive true n.day && withinOneWeek d n.day))
  let paper := q.first.any directPaper
  let topics := q.first.any (fun n => allNoticeTopics n.topics)
  [showIf active (.finding "First notice compliant under the 2029 version" (timelyFirstAidNotice true q)),
   showIf (active && !prompt) (.duty "Deliver within seven days before or after furnishing the wage summary."),
   showIf (active && !paper) (.duty "Hand the first notice to the employee or mail it to the last known address."),
   showIf (active && !topics) (.duty "Include substantially the §19854 language."),
   showIf active (.finding "March notice, for which electronic delivery remains available" (timelySecondAidNotice true q)),
   showIf (!active && aidVersionActive false q.audience.noticeDay)
     (.reference "RTC §19853(e) temporary first-notice email provisions through 2028.")]

def paperNotice : AidCommunications :=
  let q := employerAidExample 2029
  {q with first := q.first.map (fun n => {n with how := .lastKnownAddress})}
def notice2029Rule := ReviewEvidence.rule firstNotice2029 paperNotice

theorem correct_medium_and_week :
    timelyFirstAidNotice true (employerAidExample 2029) = false ∧
    timelyFirstAidNotice true paperNotice = true ∧
    timelySecondAidNotice true paperNotice = true ∧
    timelyFirstAidNotice true {paperNotice with summaryGivenToAnyEmployee := some ⟨2029,2,5⟩} = false := by
  decide +kernel

-- Describes what the text says. The employee's age is irrelevant to the
-- duty to include the FYTC information.
structure FosterText where
  refundable : Bool
  currentAndFormerYouth : Bool
  firstAge : Nat
  lastAge : Nat
  earliestFosterAge : Nat
  certainBenefitsUnaffected : Bool
  deriving Repr, ToJson, FromJson

def fosterMeaning (f : FosterText) :=
  f.refundable && f.currentAndFormerYouth && f.firstAge == 18 && f.lastAge == 25 &&
    f.earliestFosterAge == 13 && f.certainBenefitsUnaffected

def withFosterText (x : AidNoticeText × Option FosterText) :=
  let others := x.1.elements.filter (· != .fosterCreditAgesAndBenefits)
  others ++ if x.2.any fosterMeaning then [.fosterCreditAgesAndBenefits] else []

def fosterEvidence (x : AidNoticeText × Option FosterText) : Findings :=
  [showIf true (.finding "FYTC message conveys each specified feature" (x.2.any fosterMeaning)),
   showIf (!(x.2.any fosterMeaning)) (.duty "Describe refundability for former and current foster youth, ages 18 through 25, in care at age 13 or older, and protection of certain public assistance benefits."),
   showIf true (.finding "All §19854 topics identified" (allNoticeTopics (withFosterText x)))]

def completeFoster : FosterText := ⟨true,true,18,25,13,true⟩
def fosterRule := ReviewEvidence.rule fosterEvidence (missingFosterNotice,some completeFoster)

theorem foster_credit_wording :
    allNoticeTopics (withFosterText (missingFosterNotice,none)) = false ∧
    allNoticeTopics (withFosterText (missingFosterNotice,some completeFoster)) = true ∧
    fosterMeaning {completeFoster with earliestFosterAge := 14} = false := by decide +kernel

structure HomeInformation where
  notice : AssessmentNotice
  statedTaxableValue : Option Nat
  deriving Repr, ToJson, FromJson

def homeCompliance (x : HomeInformation) : Bool × Bool × Bool :=
  let n := x.notice
  (n.rollComplete.valid && n.notified.any (fun d => d.valid && d.stamp ≤ n.rollComplete.stamp),
   n.hearingPeriodAndPlace && n.stipulationAndRequestMethod && x.statedTaxableValue == some n.after,
   n.personalOrRegularMailLastKnown)

def homeCommunication (x : HomeInformation) : Findings :=
  let required := homeNoticeRequired x.notice
  let (timely,content,delivery) := homeCompliance x
  [showIf true (.finding "Notice required" required),
   showIf required (.finding "Notice requirements fulfilled" (timely && content && delivery)),
   showIf (required && !timely) (.duty "Notify the assessee by local roll completion."),
   showIf (required && !content) (.duty "State the new taxable value, hearing and protest period and place, and the §1607 stipulation and request procedures."),
   showIf (required && !delivery) (.duty "Deliver personally or by regular U.S. mail to the latest address known to the assessor."),
   showIf required (.finding "Validity of assessment and taxes survives failure to notify or receive notice" true)]

def homeIncrease : HomeInformation :=
  ⟨{annualNotice with after := 105000, annualInflationOnly5813 := false},none⟩
def completeHome : HomeInformation :=
  ⟨{homeIncrease.notice with
    notified := some ⟨2025,6,30⟩, hearingPeriodAndPlace := true,
    stipulationAndRequestMethod := true, personalOrRegularMailLastKnown := true},some 105000⟩
def homeNoticeRule := ReviewEvidence.rule homeCommunication completeHome

theorem independent_notice_defects :
    homeNoticeRequired annualNotice = false ∧ homeNoticeRequired homeIncrease.notice = true ∧
    homeCompliance homeIncrease = (false,false,false) ∧ homeCompliance completeHome = (true,true,true) ∧
    homeCompliance {completeHome with statedTaxableValue := some 100000} = (true,false,true) ∧
    homeCompliance {completeHome with notice := {completeHome.notice with notified := some ⟨2025,7,1⟩}} =
      (false,true,true) := by decide +kernel
end TaxLaw.ReviewProcedure
