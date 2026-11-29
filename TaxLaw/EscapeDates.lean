import TaxLaw.EscapeValue
namespace TaxLaw.EscapeRoll
open SourceReading Procedure Merchants Lean
inductive Term where
 | allAffectedYears | nominal (anniversary : Date)
 deriving Repr,DecidableEq,ToJson
structure Period where
  escapedYear : Nat
  landTrustTaxTrigger : Option Date
  changedOwnershipOrControl : Bool
  penalty503 : Bool
  notFiled480Point1Or2 : Bool
  penalty504 : Bool
  unrecordedOwnershipUntimely480Or480Point3 : Bool
def limitation (p : Period) : Term :=
 match p.landTrustTaxTrigger with
 | some d => .nominal ⟨d.year+6,1,1⟩
 | none =>
   if p.changedOwnershipOrControl && (p.penalty503 || p.notFiled480Point1Or2)
   then .allAffectedYears
   else .nominal ⟨p.escapedYear+(if p.penalty504 || p.unrecordedOwnershipUntimely480Or480Point3 then 8 else 4),7,1⟩
theorem overrides_eight (q : Period) (h : q.landTrustTaxTrigger=none)
  (c : q.changedOwnershipOrControl) (f : q.notFiled480Point1Or2) :
 limitation q = .allAffectedYears := by simp [limitation,h,c,f]

def noSmallRoll (ordinance : Bool) (tax cost : Nat) := ordinance && tax<cost && tax≤5000
theorem small_boundary (cost : Nat) (gt : 5000<cost) :
 noSmallRoll true 5000 cost ∧ noSmallRoll true 5001 cost = false := by simp [noSmallRoll,gt]
def unsecured (afterJuly1 unreportedTransferCase beforeEntry purchaserOrLienForValue : Bool) :=
 (afterJuly1 || unreportedTransferCase) && beforeEntry && purchaserOrLienForValue
def balance (proposedLiabilities validRefunds : Nat) :=
 (proposedLiabilities-validRefunds,validRefunds-proposedLiabilities,proposedLiabilities<validRefunds)
def adjusted (validThrough firstNotice : Date) : Date :=
 let after90 := California.Statute.plusDays 90 firstNotice
 if firstNotice.stamp≤validThrough.stamp && validThrough.stamp<after90.stamp then after90 else validThrough
theorem no_revival (endDay first : Date) (h : endDay.stamp<first.stamp) :
 adjusted endDay first=endDay := by simp [adjusted,Nat.not_le.mpr h]
structure Timetable where
  lastDayIncludingWrittenExtensions : Date
  validFirstProposalDelivered : Date
  otherProposalsSameYear : List Date
  dateEntered : Date
  separateSection534NoticeSatisfied : Bool
  mailingPrinted : Date
  postmark : Option Date
  withinSection534bRelationBack : Bool
  legallyNotified : Date
  ordinaryDatesAndNoticeRouteConfirmed : Bool
  deriving Repr,ToJson,FromJson
def extended (t : Timetable) := adjusted t.lastDayIncludingWrittenExtensions t.validFirstProposalDelivered
theorem second_no_restart (q : Timetable) (rest : List Date) :
 extended {q with otherProposalsSameYear := rest} = extended q := rfl
def appealFrom (t : Timetable) :=
 ParcelClaims.later t.mailingPrinted (t.postmark.getD t.mailingPrinted)
structure Timeline where
  assessmentDeadline : Date
  correspondingRefundExtension : Option Date
  firstEnrollment : Date
  tooSoon : Bool
  timelyIfDeemedMade : Option Bool
  appealByNominal : Option Date
  deriving Repr,ToJson,DecidableEq
def dates (t : Timetable) : Timeline :=
 let day := extended t
 let proposed := California.Statute.plusDays 10 t.validFirstProposalDelivered
 let effective := if t.withinSection534bRelationBack then t.dateEntered else t.legallyNotified
 ⟨day,if day != t.lastDayIncludingWrittenExtensions then some day else none,
   proposed,t.dateEntered.stamp<proposed.stamp,
   if t.separateSection534NoticeSatisfied then some (decide (effective.stamp≤day.stamp)) else none,
   if t.separateSection534NoticeSatisfied then some (California.Statute.plusDays 60 (appealFrom t)) else none⟩
theorem notice_not_merged (t : Timetable) (h : t.separateSection534NoticeSatisfied=false) :
 (dates t).timelyIfDeemedMade=none ∧ (dates t).appealByNominal=none := by simp [dates,h]
def verify (t : Timetable) : Except String Timeline :=
 if !t.ordinaryDatesAndNoticeRouteConfirmed ||
   ![t.lastDayIncludingWrittenExtensions,t.validFirstProposalDelivered,t.dateEntered].all California.Date.valid ||
   t.otherProposalsSameYear.any (fun d => !d.valid || d.stamp<t.validFirstProposalDelivered.stamp) ||
   (t.separateSection534NoticeSatisfied &&
      (!t.mailingPrinted.valid || !t.legallyNotified.valid || t.postmark.any (fun d => !d.valid) ||
       t.legallyNotified.stamp<t.dateEntered.stamp)) then
 .error "Validate date limits, chronology, filing route, notice contents and relation back."
 else .ok (dates t)
def mailedExample (approved : Bool) : Timetable :=
 ⟨⟨2025,6,30⟩,⟨2025,6,4⟩,[⟨2025,8,30⟩],⟨2025,9,2⟩,approved,
   ⟨2025,9,15⟩,some ⟨2025,9,19⟩,true,⟨2025,9,19⟩,true⟩
def securedYearUnsecuredRoll : Article "CA:531.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (afterJuly,unreportedChange,buyerBeforeEntry,bonaFideForValue) := q
    unsecured afterJuly unreportedChange buyerBeforeEntry bonaFideForValue)⟩
def taxDeed : Article "CA:531.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (invalidDeedAndCanceled,notDeclaredDefault,redeemedAndDeeded,notAssessableSecuredTaxDeedOtherAgency) := q
    notAssessableSecuredTaxDeedOtherAgency && (invalidDeedAndCanceled || notDeclaredDefault || redeemedAndDeeded))⟩
def tenDays : Article "CA:531.8" :=
  ⟨onFacts (fun q : Timetable => (dates q).tooSoon)⟩
def lowAssessment : Article "CA:531.9" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (ordinance,taxCents,administrationCents) := q
    noSmallRoll ordinance taxCents administrationCents)⟩
def annualLimit : Article "CA:532" :=
  ⟨onFacts limitation⟩
def ninetyDays : Article "CA:532.1" :=
  ⟨onFacts extended⟩
def constructionFailure : Article "CA:532.2" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (abandoned,completed,previouslyExempt,eligibleAtEnd) := q
    WelfareLand.recaptureValue abandoned completed previouslyExempt eligibleAtEnd)⟩
def creditAndNotify : Article "CA:533" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (inAuditLiability,allowedOffsets) := q
    balance inAuditLiability allowedOffsets)⟩
def finalNotice : Article "CA:534" :=
  ⟨onFacts verify⟩
def intangibles : Article "CA:535" :=
  ⟨CivicProperty.institution "This article does not apply to intangibles."⟩
def nextReimbursement : Article "CA:536" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (stateOverpaidDueToExemption,repaid) := q
    stateOverpaidDueToExemption-repaid)⟩
def judgmentCorrection : Article "CA:538" :=
  ⟨direct (fun x : Bool × Date => x.1)
  (fun (_upholdingJudgment,finalDate) => California.Statute.plusDays 60 finalDate)⟩
end TaxLaw.EscapeRoll
