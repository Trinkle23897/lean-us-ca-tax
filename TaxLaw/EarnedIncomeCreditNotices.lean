import TaxLaw.AntipovertyCreditInformation
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive AidDelivery where
  | inPerson | lastKnownAddress | otherMail | phone | bulletinBoard | officeMail | email | otherElectronic | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ElectronicOptIn where
  | affirmativeWriting | affirmativeElectronicAcknowledgment | oral | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure SentAidNotice where
  day : Date
  how : AidDelivery
  topics : List AidLanguage
  chosenEmailAccount : Bool
  pdfJpegOrOtherImage : Bool
  atRegularlyScheduledContact : Bool
  bothNotifications : Bool
  deliveredByServingIntermediary : Bool
  deriving Repr, ToJson, FromJson
-- Evaluate one employee for each wage-summary trigger, or one
-- public recipient for the notification year. The employee need
-- not have received the wage summary that triggered the duty.
structure AidCommunications where
  audience : AidAudience
  summaryGivenToAnyEmployee : Option Date
  first : Option SentAidNotice
  second : Option SentAidNotice
  optIn : ElectronicOptIn
  employerAdverseActionForNonconsent : Bool
  agencyDirectlyCommunicates : Bool
  publicNotifications : List SentAidNotice
  deriving Repr, ToJson, FromJson
def aidVersionActive (future : Bool) (day : Date) :=
  day.valid && day.year ≥ 2024 && decide (day.year ≥ 2029) == future
def electronicConsent (e : ElectronicOptIn) := e == .affirmativeWriting || e == .affirmativeElectronicAcknowledgment
def firstImageByEmail (x : SentAidNotice) (optIn : ElectronicOptIn) :=
  aidVersionActive false x.day && x.how == .email && x.chosenEmailAccount &&
    x.pdfJpegOrOtherImage && electronicConsent optIn
def directPaper (x : SentAidNotice) := x.how == .inPerson || x.how == .lastKnownAddress
def electronicAidDelivery (x : SentAidNotice) := x.how == .email || x.how == .otherElectronic
def withinOneWeek (summary notice : Date) :=
  summary.valid && notice.valid && civilDay notice ≤ civilDay summary + 7 && civilDay summary ≤ civilDay notice + 7
def timelyFirstAidNotice (future : Bool) (q : AidCommunications) :=
  notifiedWorker q.audience && q.summaryGivenToAnyEmployee.any fun d =>
    q.first.any (fun x => aidVersionActive future x.day && withinOneWeek d x.day &&
      (directPaper x || firstImageByEmail x q.optIn) && allNoticeTopics x.topics)
def timelySecondAidNotice (future : Bool) (q : AidCommunications) :=
  notifiedWorker q.audience && q.first.any fun a => a.day.valid && q.second.any fun b =>
    aidVersionActive future b.day && a.day.year == b.day.year && b.day.month == 3 &&
      a.day.stamp ≤ b.day.stamp && (directPaper b || electronicAidDelivery b) && allNoticeTopics b.topics
def publicContactPermitted (x : SentAidNotice) :=
  x.how == .inPerson || (x.atRegularlyScheduledContact &&
    (x.how == .phone || x.how == .lastKnownAddress || x.how == .otherMail || electronicAidDelivery x))
def publicAidNoticeGiven (future : Bool) (q : AidCommunications) :=
  publicAidRecipient q.audience && q.publicNotifications.any fun x =>
    aidVersionActive future x.day && x.day.year == q.audience.noticeDay.year &&
      (!x.deliveredByServingIntermediary || !q.agencyDirectlyCommunicates) &&
      (x.day.month ≤ 3 || (x.bothNotifications && publicContactPermitted x)) &&
      allNoticeTopics x.topics
theorem later_first_notice_requires_paper (x : SentAidNotice) (opt : ElectronicOptIn)
    (h : x.day.year ≥ 2029) : firstImageByEmail x opt = false := by
  simp [firstImageByEmail,aidVersionActive,h]
def informationalNoticeRows (src : String) (future : Bool) (q : AidCommunications) : Plan Effect :=
  let x := q.audience
  let active := aidVersionActive future x.noticeDay
  let worker := active && notifiedWorker x
  let recipient := active && publicAidRecipient x
  let firstDay := (q.first.map (·.day)).getD (q.summaryGivenToAnyEmployee.getD x.noticeDay)
  let primary := notifiedWorker x && aidVersionActive future firstDay && q.summaryGivenToAnyEmployee.any Date.valid
  let first := timelyFirstAidNotice future q
  let second := timelySecondAidNotice future q
  let adverse := worker && !electronicConsent q.optIn
  let coveredNotice (ok : Bool) := clause ok False (Effect.instruction "Stated dates, method and content meet this notification check.")
  let bothEligible := recipient && publicAidNoticeGiven future q
  let required := [
    [clause primary False (Effect.instruction "Notify every covered employee of possible eligibility for VITA, CalFile and federal and state antipoverty credits including both EITCs within seven days either side of giving a wage summary such as W-2 or 1099 to any employee."),
     coveredNotice first,
     clause (primary && !first) False (.review "Check proximity to the wage summary, first delivery route and substantial equivalence.")],
    [clause primary False (.instruction "Give every employee a second notice during March of the year of the first notice."),
     clause primary False (.deadline ⟨firstDay.year,3,31⟩),coveredNotice second],
    [clause recipient False (.instruction "Notify each program recipient annually in January through March, or give both notifications during a qualifying scheduled or in-person contact."),
     coveredNotice bothEligible,clause (recipient && !bothEligible) False (.review "Check annual or alternative delivery and content.")],
    directRow (recipient && !q.agencyDirectlyCommunicates) "Indirect communication may use agencies, districts or regulated entities serving eligible persons or households.",
    directRow recipient "Encourage the most effective method retaining substantially the §19854 language.",
    directRow worker "Deliver to the employee in person or mail to the last known address, subject to statutory electronic options.",
    directRow worker "Employer-created notices must substantially convey the §19854 text.",
    directRow worker "Electronic delivery is permitted for the March notification.",
    directRow worker "Bulletin-board posting and office mail are encouraged supplemental channels and cannot discharge the notification duty."]
  let history := [
    directRow (x.noticeDay.valid && x.noticeDay.year ≥ 2017) "Apply Chapter 294 amendments beginning January 1, 2017.",
    directRow (x.noticeDay.valid && x.noticeDay.year ≥ 2024) "Apply Chapter 55 amendments beginning January 1, 2024."]
  let firstEmail := [
    [clause (worker && electronicConsent q.optIn) False
      (Effect.instruction "After affirmative written or electronic opt-in the first notice may be emailed as PDF, JPEG or other digital image to the employee's chosen account."),
     coveredNotice (first && q.first.any (fun n => firstImageByEmail n q.optIn))],
    [clause adverse False (.instruction "No discharge, discrimination, retaliation or other adverse action for failing to opt in."),
     clause (adverse && q.employerAdverseActionForNonconsent) False (.instruction "Prohibited adverse action.")]]
  if future then
    ⟨src,required ++ history ++ [directRow active "This version becomes operative January 1, 2029."]⟩
  else
    ⟨src,required ++ firstEmail ++ history ++
      [directRow active "The temporary amendments apply to notices from January 1, 2024.",
       directRow (x.noticeDay.valid && x.noticeDay.year ≥ 2029) "This version was repealed January 1, 2029."]⟩
def employerAidExample (year : Nat) : AidCommunications :=
  let a := creditNoticeAudience year
  let notice : SentAidNotice := ⟨a.noticeDay,.email,noticeLanguage,true,true,false,false,false⟩
  ⟨a,some ⟨year,2,4⟩,some notice,some {notice with day := ⟨year,3,15⟩},.affirmativeWriting,false,
    false,[{notice with day := ⟨year,5,9⟩,how := .inPerson,bothNotifications := true,deliveredByServingIntermediary := true}]⟩
theorem sunset_affects_first_email_only :
    let old := employerAidExample 2028
    let later := employerAidExample 2029
    timelyFirstAidNotice false old ∧ ¬timelyFirstAidNotice false {old with optIn := .oral} ∧
    ¬timelyFirstAidNotice false {old with summaryGivenToAnyEmployee := some ⟨2028,2,5⟩} ∧
    ¬timelyFirstAidNotice true later ∧ timelySecondAidNotice true later ∧ publicAidNoticeGiven true later :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
