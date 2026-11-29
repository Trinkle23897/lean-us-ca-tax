import TaxLaw.CourtProceeding
namespace TaxLaw.Examination
open SourceReading Procedure Merchants Lean
abbrev add := California.Statute.plusDays
structure Contact where
  date : Date
  notice : Date
  recordsRequested : Option Date
  authorized : Bool
  agencyDeterminedGoodCauseJeopardyOrReprisal : Bool
  pendingCriminalInquiry : Bool
  deriving Repr, ToJson, FromJson
def excluded (q : Contact) :=
  q.authorized || q.agencyDeterminedGoodCauseJeopardyOrReprisal || q.pendingCriminalInquiry
structure FederalContact where
  event : Contact
  startPeriod : Date
  endPeriodInclusive : Date
  gaveNoticeOfIntentionAndHadIntent : Bool
  deriving Repr, ToJson, FromJson
structure StateContact where
  event : Contact
  suppliedReasonableAdvanceNoticeAndExplainedRecordRequest : Bool
  sameAddressUndeliverableNoForwarding : Bool
  consolidatedWithNotifiedExistingUnpaid : Bool
  deriving Repr, ToJson, FromJson
structure NoticeRule where
  excludedCompletely : Bool
  advanceNoticeRequired : Bool
  compliantOrdinaryNotice : Bool
  passesIRSManualEarliestContact : Option Bool
  periodicFederalRecord : Bool
  requestRequiresRecordHere : Option Bool
  lastNominalRequestHere : Option Date
  deriving Repr, ToJson, DecidableEq
def notTriggered : NoticeRule := ⟨true,false,false,none,false,some false,none⟩
def usNotice (x : FederalContact) : NoticeRule :=
  let q := x.event
  if excluded q then notTriggered else
    let inside := x.startPeriod.stamp ≤ q.date.stamp && q.date.stamp ≤ x.endPeriodInclusive.stamp
    let valid := inside && x.gaveNoticeOfIntentionAndHadIntent &&
       (add 45 q.notice).stamp ≤ x.startPeriod.stamp &&
       x.endPeriodInclusive.stamp < (months x.startPeriod 12).stamp
    ⟨false,true,valid,some ((add 46 q.notice).stamp ≤ q.date.stamp),inside,
       if inside then some q.recordsRequested.isSome else none,none⟩
def caNotice (x : StateContact) : NoticeRule :=
   let q := x.event
   if excluded q then notTriggered else
    let endAt := months q.notice 12
    let required := !x.sameAddressUndeliverableNoForwarding && !x.consolidatedWithNotifiedExistingUnpaid
    let inside := x.suppliedReasonableAdvanceNoticeAndExplainedRecordRequest &&
      q.notice.stamp < q.date.stamp && q.date.stamp ≤ endAt.stamp
    let last := add 60 endAt
    ⟨false,required,inside,none,false,
      if inside then some (q.recordsRequested.any (fun d => d.stamp ≤ last.stamp)) else none,
      if inside then some last else none⟩
def IRSadvance : Article "US:7602" := ⟨onFacts usNotice⟩
def FTBadvance : Article "CA:19504.7" := ⟨onFacts caNotice⟩
theorem exception_us (x : FederalContact) (h : x.event.authorized) : usNotice x = notTriggered := by
 simp [usNotice,excluded,h]
theorem state_mail_only (x : StateContact) (h : excluded x.event=false) (k : x.sameAddressUndeliverableNoForwarding) :
  (caNotice x).advanceNoticeRequired=false ∧ (caNotice x).excludedCompletely=false := by
 simp [caNotice,h,k]
structure Inquiry where
  us : FederalContact
  ca : StateContact
  actualCoveredContactsSeparateFactsPeriodsOtherExceptionsAndCalendarChecked : Bool
  deriving Repr, ToJson, FromJson
structure Contacts where
  irs : NoticeRule
  ftb : NoticeRule
  deriving Repr, ToJson, DecidableEq
def confirmed (q : Contact) :=
  q.date.valid2025 && q.notice.valid &&
    q.recordsRequested.all (fun d => d.valid && d.stamp ≥ q.date.stamp)
def contacts (x : Inquiry) : Except String Contacts := do
   if !x.actualCoveredContactsSeparateFactsPeriodsOtherExceptionsAndCalendarChecked ||
      !confirmed x.ca.event || !confirmed x.us.event || !x.us.startPeriod.valid ||
      !x.us.endPeriodInclusive.valid || x.us.endPeriodInclusive.stamp < x.us.startPeriod.stamp then
     throw "Confirm separate covered third-party contacts and ordinary periods in 2025."
   return ⟨usNotice x.us,caNotice x.ca⟩
def reached (n extra : Nat) (permission : Bool := false) : Inquiry :=
  let start : Date := ⟨2025,1,6⟩
  let event : Contact := ⟨add n start,start,some (add extra (months start 12)),permission,false,false⟩
  let caStart : Date := ⟨2025,1,9⟩
  let caEvent := {event with notice := caStart, recordsRequested := some (add extra (months caStart 12))}
  ⟨⟨event,add 45 start,⟨2025,12,15⟩,true⟩,⟨caEvent,true,false,false⟩,true⟩
end TaxLaw.Examination
