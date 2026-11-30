import TaxLaw.FranchiseReviewGrounds
import TaxLaw.BeforeLevy

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- §§19225 and 21015.5 were both added by 1999, chapter 348.
def collectionProcessApplies (began : Date) :=
  began.valid && civilDay ⟨2000,1,1⟩ + 180 < civilDay began
theorem operative_after_day_180 :
    collectionProcessApplies ⟨2000,6,29⟩ = false ∧
    collectionProcessApplies ⟨2000,6,30⟩ := by decide +kernel

inductive ProcessItem where
  | amount | phone | reviewWindow | actionAndRights | levyLaw | saleProcedure
  | independentReviewAndProcedure | alternativesIncluding19008 | release
  deriving Repr, DecidableEq, ToJson, FromJson
def levyItems : List ProcessItem :=
  [.amount,.phone,.reviewWindow,.actionAndRights,.levyLaw,.saleProcedure,
   .independentReviewAndProcedure,.alternativesIncluding19008,.release]
def lienItems : List ProcessItem :=
  [.amount,.reviewWindow,.independentReviewAndProcedure,.release]
structure ProcessRecord where
  collectionBegan : Date
  firstLevyOrLienRecorded : Date
  writtenNoticeMailed : Option Date
  plainLanguage : Bool
  contents : List ProcessItem
  requested : Option Date
  earlierReviewUnderThisSectionForSamePeriod : Bool
  officerInvolvedBeforeFirstReviewUnderEitherSection : Bool
  waivedIndependence : Bool
  issue : ReviewIssue
  deriving Repr, ToJson, FromJson
def processDates (r : ProcessRecord) :=
  collectionProcessApplies r.collectionBegan && r.firstLevyOrLienRecorded.valid &&
    r.collectionBegan.stamp ≤ r.firstLevyOrLienRecorded.stamp
def independentReviewer (r : ProcessRecord) :=
  !r.officerInvolvedBeforeFirstReviewUnderEitherSection || r.waivedIndependence
def requiredContents (r : ProcessRecord) (items : List ProcessItem) :=
  r.plainLanguage && items.all r.contents.contains
def reviewProcedure (applies reviewing : Bool) (r : ProcessRecord) : List (List (Norm Effect)) :=
  [directRow applies "Advocate shall establish an independent departmental administrative review procedure.",
   [clause reviewing False (Effect.instruction "Provide the requested independent review."),
    clause (applies && r.earlierReviewUnderThisSectionForSamePeriod) False
       (.instruction "One review under this section per taxable period.")],
   [clause reviewing False (.instruction "Exempt review from Government Code §11400 ff."),
    clause (reviewing && !independentReviewer r) False
      (.instruction "Assign officers without prior involvement in this unpaid tax or obtain the taxpayer's waiver.")]]

structure PriorHold where
  part10Or102 : Bool
  finalAndOtherwiseDue : Bool
  holdBegin : Date
  holdEnd : Date
  noticeAfterHold : Option Date
  deriving Repr, ToJson, FromJson
def prolongedHold (h : PriorHold) :=
  h.part10Or102 && h.finalAndOtherwiseDue && h.holdBegin.valid && h.holdEnd.valid &&
    (Procedure.months h.holdBegin 6).stamp < h.holdEnd.stamp
def missingHoldMail (h : Option PriorHold) (act : Date) :=
  h.any (fun p => prolongedHold p &&
    !p.noticeAfterHold.any (fun d => d.valid && p.holdEnd.stamp ≤ d.stamp && d.stamp < act.stamp))

structure LevyProcedure where
  record : ProcessRecord
  levyAction : Bool
  lienAction : Bool
  firstClassToRecordAddress : Bool
  priorNoticeForPeriod : Bool
  consolidatedWithPreviouslyNotifiedDebt : Bool
  undeliveredSameAddressNoForward : Bool
  jeopardy19081Or19082 : Bool
  abeyance : Option PriorHold
  additionalRequestPortion : Bool
  reviewPending : Bool
  finalDetermination : Option Date
  postLevyReviewRequested : Bool
  deriving Repr, ToJson, FromJson
def ordinaryProcess (q : LevyProcedure) :=
  processDates q.record && q.levyAction && !q.jeopardy19081Or19082
def priorMailRequired (q : LevyProcedure) :=
  ordinaryProcess q && !q.priorNoticeForPeriod &&
    !q.consolidatedWithPreviouslyNotifiedDebt && !q.undeliveredSameAddressNoForward
def reviewInTime (r : ProcessRecord) :=
  r.requested.any (fun t => t.valid && r.writtenNoticeMailed.any (fun n =>
    n.valid && Procedure.withinDays (civilDay n) 30 (civilDay t)))
def retainRequest (q : LevyProcedure) :=
  !disregardPortion q.record.issue || q.additionalRequestPortion
def levyProcedure (q : LevyProcedure) : TraderRights.ProcessNotice :=
  let r := q.record
  let sent := r.writtenNoticeMailed.filter (fun d =>
    d.valid && q.firstClassToRecordAddress && requiredContents r levyItems)
  let timely := ordinaryProcess q && retainRequest q && reviewInTime r
  let final := q.finalDetermination.filter (fun d =>
    d.valid && !q.reviewPending && r.requested.any (fun t => t.stamp ≤ d.stamp))
  ⟨false,q.jeopardy19081Or19082,false,r.firstLevyOrLienRecorded,sent,false,false,timely,
    r.earlierReviewUnderThisSectionForSamePeriod,r.officerInvolvedBeforeFirstReviewUnderEitherSection,
    r.waivedIndependence,q.reviewPending,false,false,final⟩
def dueAfterAbeyance (q : LevyProcedure) :=
  processDates q.record && !q.jeopardy19081Or19082 && (q.levyAction || q.lienAction) &&
    missingHoldMail q.abeyance q.record.firstLevyOrLienRecorded
def preLevyBlocked (q : LevyProcedure) :=
  (priorMailRequired q && !TraderRights.noticePass (levyProcedure q)) ||
    (TraderRights.treatment (levyProcedure q)).levySuspendedHere || dueAfterAbeyance q

def preLevyRows (src : String) (q : LevyProcedure) : Plan Effect :=
  let r := q.record
  let urgent := processDates r && q.levyAction && q.jeopardy19081Or19082
  let applies := ordinaryProcess q
  let needed := priorMailRequired q
  let process := TraderRights.treatment (levyProcedure q)
  let reviewing := process.ordinaryRequestedReview || (urgent && q.postLevyReviewRequested &&
     !r.earlierReviewUnderThisSectionForSamePeriod && retainRequest q)
  let requestDeadline := r.writtenNoticeMailed.filter Date.valid |>.map (California.Statute.plusDays 30)
  let missing (kind : ProcessItem) := directRow (needed && !r.contents.contains kind)
  let notice := [
    [clause (preLevyBlocked q) False (Effect.instruction "Defer the affected collection action until the applicable procedural barrier is removed."),
     clause applies (q.priorNoticeForPeriod || q.consolidatedWithPreviouslyNotifiedDebt || q.undeliveredSameAddressNoForward)
         (.instruction "Written notice of the right to review is required before levy, once per period subject to (f).")],
    [clause needed False (.instruction "First-class mail to the address of record at least 30 days before the first levy for this amount and period."),
     clause (applies && q.undeliveredSameAddressNoForward) False
          (.instruction "Prior mail to that address returned without forwarding address excuses the ordinary notice.")],
    directRow (needed && !requiredContents r levyItems) "Complete the notice in simple, nontechnical terms.",
    missing .amount "Include unpaid tax amount.",
    missing .phone "Include telephone contact.",
    [clause needed False (.instruction "Specify the right to request review during the 30-day period."),
     clause (applies && requestDeadline.isSome) False (.deadline (requestDeadline.getD r.collectionBegan))],
    missing .actionAndRights "State proposed actions, affected rights and all five procedural matters.",
    missing .levyLaw "State California law on levy and sale.",
    missing .saleProcedure "State levy and sale procedures.",
    missing .independentReviewAndProcedure "Explain independent review and how to obtain it.",
    missing .alternativesIncluding19008 "Describe alternatives including §19008 installments.",
    missing .release "Explain legal requirements and procedures for levy release."]
  let earliest := process.earliestRelevantPeriodCanExpire
  let outcome := [
    [clause process.levySuspendedHere False (Effect.instruction "Suspend the affected levy actions while review is pending."),
     clause earliest.isSome False (.deadline (earliest.getD r.collectionBegan)),
     clause earliest.isSome False (.instruction "No relevant period may expire before the fifteenth day after final determination."),
     clause (q.finalDetermination.isSome && process.ordinaryRequestedReview && earliest.isNone) False
       (.review "Check finality and dates of the review.")],
    directRow urgent "Jeopardy exception. Provide reasonable opportunity for the described review after levy.",
    directRow (dueAfterAbeyance q) "After this hold mail fresh notice before levy or filing or recording a lien.",
    directRow (collectionProcessApplies r.collectionBegan) "Collection action began after the operative threshold.",
    [clause ((applies || urgent) && frivolousBasis r.issue.portionGrounds) False
       (.instruction "FTB may disregard this portion of the request as never submitted."),
     clause ((applies || urgent) && disregardPortion r.issue) False
       (.instruction "Disregarded portion cannot receive further administrative or judicial review.")]]
  ⟨src,notice ++ reviewProcedure (applies || urgent) reviewing r ++ reviewCriteria reviewing true r.issue ++ outcome⟩

def initialLevy : LevyProcedure :=
  let r : ProcessRecord :=
    ⟨⟨2025,1,1⟩,⟨2025,4,1⟩,some ⟨2025,3,2⟩,true,levyItems,none,false,false,false,changedSpousalIssue⟩
  ⟨r,true,false,true,false,false,false,false,none,false,false,none,false⟩
theorem prelevy_thirtieth_day :
    let r := initialLevy.record
    preLevyBlocked initialLevy = false ∧
    preLevyBlocked {initialLevy with record := {r with writtenNoticeMailed := some ⟨2025,3,3⟩}} ∧
    preLevyBlocked {initialLevy with record := {r with requested := some ⟨2025,4,1⟩},reviewPending := true} :=
  by decide +kernel
theorem hold_longer_than_six_months :
    let h : PriorHold := ⟨true,true,⟨2024,8,1⟩,⟨2025,2,2⟩,none⟩
    prolongedHold {h with holdEnd := ⟨2025,2,1⟩} = false ∧
    dueAfterAbeyance {initialLevy with levyAction := false,lienAction := true,abeyance := some h} :=
  by decide +kernel

structure LienProcedure where
  record : ProcessRecord
  person19221 : Bool
  recordedUnder7150Or7220 : Bool
  mailingObservedCivilCode2885 : Bool
  holidays : List Date
  concurrentReviewPracticable : Bool
  deriving Repr, ToJson, FromJson
def fifthDay (x : LienProcedure) :=
  if x.record.firstLevyOrLienRecorded.valid && x.holidays.all Date.valid then
    TraderRights.businessAfter x.record.firstLevyOrLienRecorded 5 x.holidays else none
def lienReviewWindow (fifth requested : Date) :=
  fifth.valid && requested.valid && fifth.stamp < requested.stamp &&
    civilDay requested ≤ civilDay fifth+15
def lienReviewRows (src : String) (x : LienProcedure) : Plan Effect :=
  let r := x.record
  let covers := processDates r && x.person19221 && x.recordedUnder7150Or7220
  let fifth := fifthDay x
  let timely := fifth.any fun d => r.requested.any (lienReviewWindow d)
  let reviewing := covers && timely && !r.earlierReviewUnderThisSectionForSamePeriod
  let mailing := x.mailingObservedCivilCode2885 && fifth.any fun d =>
    r.writtenNoticeMailed.any (fun t => t.valid && d.stamp ≤ t.stamp)
  let day := fifth.getD r.collectionBegan
  let hasDate := covers && fifth.isSome
  let notice := [
    directRow covers "Notify the §19221 person in writing of filing or recording the state lien notice.",
    [clause hasDate False (Effect.deadline day),
     clause covers False (.instruction "Mail per Civil Code §2885 no less than five business days after filing."),
     clause (covers && !mailing) False (.review "Verify fifth business day, mailing date and Civil Code compliance.")],
    directRow (covers && !requiredContents r lienItems) "Complete the notice in simple, nontechnical terms.",
    directRow covers "Specify the unpaid tax amount.",
    [clause covers False (.instruction "Specify the right to request review in this period, including both endpoints."),
     clause hasDate False (.deadline (California.Statute.plusDays 1 day)),
     clause hasDate False (.deadline (California.Statute.plusDays 15 day))],
    directRow covers "Explain independent review and how to obtain it.",
    directRow covers "Explain release of property liens."]
  -- Incorporate each consequence of §21015.5(c) in the §19225(c) row.
  let criteria := (reviewCriteria reviewing false r.issue).flatten
  ⟨src,notice ++ reviewProcedure covers reviewing r ++ [
    directRow (reviewing && x.concurrentReviewPracticable) "Hold jointly with the §21015.5 review.",
    criteria,directRow (collectionProcessApplies r.collectionBegan) "Action initiated after the operative threshold."]⟩
theorem lien_request_window :
    lienReviewWindow ⟨2025,1,10⟩ ⟨2025,1,10⟩ = false ∧
    lienReviewWindow ⟨2025,1,10⟩ ⟨2025,1,25⟩ ∧
    lienReviewWindow ⟨2025,1,10⟩ ⟨2025,1,26⟩ = false := by decide +kernel

end TaxLaw.StateProcedureLaw
