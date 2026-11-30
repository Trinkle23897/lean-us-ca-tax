import TaxLaw.CountyBooksAndBills
import TaxLaw.DistrictPortions
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open CountyEqualization (earlier within posted sixty)

inductive Appellant where
  | ownerOrDirectTaxInterest | authorizedAgent | retainedCaLawyerWithAuthorityAndNumber | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure AppealForm where
  signer : Appellant
  stateFormWrittenVerified : Bool
  facts : Bool
  opinionCents : Option Nat
  signedPerjuryCertification : Bool
  electronicSignature : Bool
  countyApprovedAuthentication : Bool
  electronicAccepted : Bool
  filedWithBoard : Date
  properMailUspsMarkOrEstablishedMailing : Option Date
  closedBeforeFiveOrHoliday : List Date
  deriving Repr, ToJson, FromJson
def appealFiling (x : AppealForm) := x.properMailUspsMarkOrEstablishedMailing.getD x.filedWithBoard
def essentialAppeal (x : AppealForm) :=
  x.stateFormWrittenVerified && x.facts && x.opinionCents.isSome &&
  x.signedPerjuryCertification && x.signer != .other && (appealFiling x).valid
def acceptedForm (x : AppealForm) :=
  essentialAppeal x && (!x.electronicSignature || (x.countyApprovedAuthentication && x.electronicAccepted))
structure AnnualAppeal where
  form : AppealForm
  year : Nat
  full619NoticeIncludesInflationToAllByAugust : Bool
  notice619Received : Option Date
  billMailed : Option Date
  perjuryAffidavitOfLateNotice : Bool
  assessorAndApplicantStipulateJudgmentError : Bool
  valueStipulation1607Filed : Bool
  assessmentNotification : Option Date
  recommendedAndEnactedResolution : Bool
  written51RequestWithDataOnForm : Bool
  request : Date
  responseMailed : Date
  incompleteReduction : Bool
  responseAttached : Bool
  deriving Repr, ToJson, FromJson
def lastCountyAppealDay (y : Nat) (allNotified : Bool) : Date :=
  if allNotified then ⟨y,9,15⟩ else ⟨y,11,30⟩
def annualStop (x : AnnualAppeal) :=
  Returns.following (lastCountyAppealDay x.year x.full619NoticeIncludesInflationToAllByAugust) x.form.closedBeforeFiveOrHoliday
def noticeWithinFifteen (received due : Option Date) :=
  due.any fun d => !received.any (fun r => r.valid && civilDay r+15 ≤ civilDay d)
def affidavitEvent (x : AnnualAppeal) :=
  if x.perjuryAffidavitOfLateNotice && noticeWithinFifteen x.notice619Received (annualStop x) then
    earlier x.notice619Received x.billMailed else none
def deadlineOptionRow (active : Bool) (deadline : Option Date) :=
  dueOn (active && deadline.isSome) (deadline.getD ⟨1,1,1⟩) ++ seek (active && deadline.isNone) "Verify date and office calendar."
def withinAppeal (f : AppealForm) (beginning last : Option Date) :=
  beginning.any (fun a => a.valid && last.any (fun b => b.valid && within (appealFiling f) a b))
def stipulatedEnd (x : AnnualAppeal) :=
  x.assessmentNotification.map fun d => OwnerRedemption.dayBefore (Procedure.months ⟨d.year,d.month,1⟩ 13)
def reconsideredEnd (x : AnnualAppeal) :=
  RollRepair.earlier ⟨x.request.year,12,31⟩ (some (California.Statute.plusDays 60 x.responseMailed))
def requestMarch (x : AnnualAppeal) := x.request.valid && x.request.year == x.year && x.request.stamp≤10000*x.year+315
def responseSeptember (x : AnnualAppeal) := x.responseMailed.valid && x.responseMailed.year == x.year && x.responseMailed.month≥9
def appealResolution (x : AnnualAppeal) :=
  x.recommendedAndEnactedResolution && x.written51RequestWithDataOnForm && requestMarch x &&
  responseSeptember x && x.incompleteReduction && x.responseAttached
def annualPeriods (x : AnnualAppeal) : List (Option Date × Option Date) :=
  let agreement := x.assessorAndApplicantStipulateJudgmentError && x.valueStipulation1607Filed
  let slow := affidavitEvent x
  [(some ⟨x.year,7,2⟩,annualStop x),(slow,slow.bind (sixty x.form.closedBeforeFiveOrHoliday)),
   (if agreement then x.assessmentNotification.map (fun d => Procedure.months ⟨d.year,d.month,1⟩ 1) else none,stipulatedEnd x),
   (if appealResolution x then some x.responseMailed else none,some (reconsideredEnd x))]
def filedPeriodEnds (x : AnnualAppeal) :=
  (annualPeriods x).filterMap (fun (a,b) => if withinAppeal x.form a b then b else none)
def acceptedAnnual (x : AnnualAppeal) := acceptedForm x.form && !(filedPeriodEnds x).isEmpty
def annualAppealRows (src : String) (x : AnnualAppeal) : Plan RegionalEffect :=
  let f := x.form
  let timely := !(filedPeriodEnds x).isEmpty
  let filed := appealFiling f
  let allNotified := x.full619NoticeIncludesInflationToAllByAugust
  let ee := f.electronicSignature
  let slow := affidavitEvent x
  let agree := x.assessorAndApplicantStipulateJudgmentError && x.valueStipulation1607Filed
  let res := appealResolution x
  ⟨src,[regionalRow (acceptedAnnual x) "Local reduction application satisfies assessed form and filing conditions.",
    startsOn true ⟨x.year,7,2⟩ ++ deadlineOptionRow allNotified (annualStop x),
    deadlineOptionRow (noticeWithinFifteen x.notice619Received (annualStop x) && x.perjuryAffidavitOfLateNotice)
      (slow.bind (sixty f.closedBeforeFiveOrHoliday)),
    deadlineOptionRow (!allNotified) (annualStop x),
    regionalRow true "Assessor advises clerk and collector whether complete notice by August 1." ++ dueOn true ⟨x.year,4,1⟩,
    regionalRow true "Clerk certifies closing day and immediately notifies BOE.",
    regionalRow true "BOE maintains statewide filing periods.", regionalRow true "621 cannot replace individual notice.",
    regionalRow f.properMailUspsMarkOrEstablishedMailing.isSome "Test postmark within period through next business day on closure.",
    deadlineOptionRow agree (stipulatedEnd x),
    regionalRow x.recommendedAndEnactedResolution "Local 51(a)(2) reassessment procedure adopted on assessor and clerk recommendation." ++
      dueOn res (reconsideredEnd x),
    parcelTest x.written51RequestWithDataOnForm, parcelTest (requestMarch x),parcelTest (responseSeptember x),
    parcelTest x.incompleteReduction,parcelTest (filed.year == x.request.year && filed.valid),parcelTest x.responseAttached,
    regionalRow true "Form gives request space and notice of written findings for a fee or waiver under 1611.5.",
    regionalRow true "Use mandatory certification in signature block.",
    parcelTest (f.signedPerjuryCertification && f.signer != .other),
    regionalRow (ee && essentialAppeal f && timely && f.countyApprovedAuthentication) "Clerk may accept electronic signature.",
    parcelTest (ee && timely && essentialAppeal f),parcelTest (ee && f.signedPerjuryCertification),
    parcelTest (ee && f.countyApprovedAuthentication)]⟩

inductive OutOfSequence where
  | supplemental75 | arbitrary501 | escaped531 | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure IrregularAppeal where
  form : AppealForm
  shouldEnrollYear : Nat
  assessed : Date
  reason : OutOfSequence
  laOrBillResolution : Bool
  personalOrOfficialAddressUsNotice : Option Date
  receivedBill : Option Date
  letter : Option CountyEqualization.Post
  bill : Option CountyEqualization.Post
  qualifyingLateAffidavit : Bool
  received75or534 : Option Date
  appealsBoard : Bool
  regularMeetingRequested : Bool
  audit469EscapeSamePlaceYear : Bool
  previouslyEqualized : Bool
  barred531_1 : Bool
  deriving Repr, ToJson, FromJson
def outsideRoll (x : IrregularAppeal) :=
  x.reason == .escaped531 || !within x.assessed ⟨x.shouldEnrollYear,1,1⟩ ⟨x.shouldEnrollYear,7,1⟩
def billAppealEnd (x : IrregularAppeal) := (x.bill.map posted).bind (sixty x.form.closedBeforeFiveOrHoliday)
def letterAppealEnd (x : IrregularAppeal) := (x.letter.map posted).bind (sixty x.form.closedBeforeFiveOrHoliday)
def auditNotification (x : IrregularAppeal) := earlier x.personalOrOfficialAddressUsNotice x.receivedBill
def effectiveAppealNotice (x : IrregularAppeal) :=
  if x.laOrBillResolution then auditNotification x else x.personalOrOfficialAddressUsNotice
def alternateBillPeriod (x : IrregularAppeal) :=
  x.qualifyingLateAffidavit && noticeWithinFifteen x.received75or534 (letterAppealEnd x)
def timelyIrregular (x : IrregularAppeal) :=
  let start := effectiveAppealNotice x
  let ordinary := x.laOrBillResolution
  outsideRoll x && x.reason != .other && !x.barred531_1 && acceptedForm x.form &&
    ((!ordinary && withinAppeal x.form start (letterAppealEnd x)) ||
     ((ordinary || alternateBillPeriod x) && withinAppeal x.form start (billAppealEnd x)))
def timelyAuditAppeal (x : IrregularAppeal) :=
  let start := auditNotification x
  acceptedForm x.form && x.audit469EscapeSamePlaceYear && !x.previouslyEqualized && !x.barred531_1 &&
    withinAppeal x.form start (start.bind (sixty x.form.closedBeforeFiveOrHoliday))
def irregularRows (src : String) (x : IrregularAppeal) : Plan RegionalEffect :=
  let out := outsideRoll x
  let start := effectiveAppealNotice x
  let listed := out && x.reason != .other
  let standard := listed && !x.laOrBillResolution
  let audit := auditNotification x
  ⟨src,[startsOn (out && start.isSome) (start.getD x.assessed) ++
      regionalRow (out && start.isNone) "Assessment ineffective pending notice.",
    regionalRow (timelyIrregular x) "Review, equalize and adjust assessment." ++
      seek (out && !listed && start.isSome) "Determine applicable period for other assessment type.",
    deadlineOptionRow standard (letterAppealEnd x) ++ deadlineOptionRow (standard && alternateBillPeriod x) (billAppealEnd x),
    deadlineOptionRow (listed && x.laOrBillResolution) (billAppealEnd x),
    regionalRow true "Supervisors may adopt the bill-date rule by resolution.",
    regionalRow (out && !x.appealsBoard && x.regularMeetingRequested) "Supervisors must equalize at regular meeting." ++
      regionalRow (out && x.appealsBoard) "Use time prescribed by supervisors' rules.",
    regionalRow (timelyAuditAppeal x) "Review original assessment of all previously unequalized property at same business location for that year." ++
      deadlineOptionRow (x.audit469EscapeSamePlaceYear && !x.previouslyEqualized) (audit.bind (sixty x.form.closedBeforeFiveOrHoliday)),
    regionalRow (!out) "In regular assessment period."]⟩
def regularExample : AnnualAppeal :=
  ⟨⟨.ownerOrDirectTaxInterest,true,true,some 57000000,true,false,false,false,⟨2025,10,18⟩,some ⟨2025,10,15⟩,[]⟩,
   2025,true,some ⟨2025,9,1⟩,some ⟨2025,10,3⟩,true,false,false,none,false,false,⟨2025,3,15⟩,⟨2025,9,4⟩,false,false⟩
def irregularExample : IrregularAppeal :=
  ⟨regularExample.form,2025,⟨2025,7,2⟩,.supplemental75,true,none,some ⟨2025,10,10⟩,none,
    some ⟨⟨2025,10,1⟩,some ⟨2025,10,3⟩⟩,false,none,true,false,false,false,false⟩
theorem exact_notice_fifteen :
    acceptedAnnual regularExample = true ∧
    acceptedAnnual {regularExample with notice619Received := some ⟨2025,8,31⟩} = false ∧
    timelyIrregular irregularExample = true ∧
    timelyIrregular {irregularExample with assessed := ⟨2025,7,1⟩} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
