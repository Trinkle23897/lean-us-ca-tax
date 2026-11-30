import TaxLaw.DeficiencySuspensions
import TaxLaw.ForeignFacts
import TaxLaw.AmnestyApplications
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

structure ContinuingDefault where
  due : Date
  reasonableCauseThrough : Option Date
  noticeMailed : Option Date
  firstCured : Option Date
  asOf : Date
  deriving Repr, ToJson, FromJson
def defaultDatesOK (q : ContinuingDefault) :=
  q.due.valid && q.asOf.valid && q.reasonableCauseThrough.all Date.valid &&
    q.noticeMailed.all (fun d => d.valid && q.due.stamp ≤ d.stamp) && q.firstCured.all Date.valid
def defaultClock (required failed : Bool) (p : ContinuingDefault) : Preparers.Continuing :=
  let deadline := Procedure.later p.due p.reasonableCauseThrough
  let endDate := Procedure.earlier p.asOf p.firstCured
  let days := p.noticeMailed.map (fun d => civilDay endDate - civilDay (Procedure.later d p.reasonableCauseThrough))
  ⟨required && defaultDatesOK p,deadline.stamp < endDate.stamp,failed,days⟩

structure RecordsDemand where
  asOf : Date
  coveredSubpoenaIssued : Option Date
  quashed : Bool
  heldInvalid19504 : Bool
  substantialTimelyCompliance : Bool
  failureNoticeCertifiedOrRegistered : Option Date
  missingRecordsCausedQuashOrInability : Bool
  limitedAgencyRequiredAndRequested : Bool
  dulyAuthorizedOrDeemedAgent : Bool
  county : String
  quashCaseIncludingAppeals : Option PendingPeriod
  complianceCaseIncludingAppeals : Option PendingPeriod
  affectedClock : Nat
  clockStartsAfter : Date
  unadjustedExpiration : Option Date
  deriving Repr, ToJson, FromJson
def recordsCourt (q : RecordsDemand) :=
  ["Los Angeles","Sacramento","San Diego","San Francisco"].contains q.county
def demandServed (q : RecordsDemand) := paidByDate q.asOf q.coveredSubpoenaIssued
def noncomplianceSent (q : RecordsDemand) :=
  q.coveredSubpoenaIssued.any (fun d => q.failureNoticeCertifiedOrRegistered.any (withinProgram d q.asOf))
def brokenSubpoena (q : RecordsDemand) :=
  demandServed q && !q.quashed && !q.heldInvalid19504 && !q.substantialTimelyCompliance && noncomplianceSent q
def lostDocuments (recordFailure : Bool) (q : RecordsDemand) :=
  recordFailure && demandServed q && q.missingRecordsCausedQuashOrInability
def refusedAgency (related : Bool) (q : RecordsDemand) :=
  related && q.limitedAgencyRequiredAndRequested && !q.dulyAuthorizedOrDeemedAgent
def recordsDiscretion (recordFailure related : Bool) (q : RecordsDemand) :=
  brokenSubpoena q || lostDocuments recordFailure q || refusedAgency related q
def reviewRecordsBy (quash : Bool) (q : RecordsDemand) :=
  (if quash then q.coveredSubpoenaIssued else q.failureNoticeCertifiedOrRegistered).map (plusDays 90)
def timelyRecordsSuit (quash : Bool) (q : RecordsDemand) : Option PendingPeriod := do
  guard (recordsCourt q && demandServed q && (quash || noncomplianceSent q))
  let first ← if quash then q.coveredSubpoenaIssued else q.failureNoticeCertifiedOrRegistered
  let suit ← if quash then q.quashCaseIncludingAppeals else q.complianceCaseIncludingAppeals
  guard (validPendingPeriod suit && suit.first.stamp ≤ q.asOf.stamp && withinProgram first (plusDays 90 first) suit.first)
  return suit
def reviewForeclosed (q : RecordsDemand) :=
  noncomplianceSent q && (reviewRecordsBy false q).any (fun d => d.stamp < q.asOf.stamp) &&
    (timelyRecordsSuit false q).isNone
def challengedDemands (q : RecordsDemand) :=
  (timelyRecordsSuit true q).toList ++ (timelyRecordsSuit false q).toList
def stateRecordsClock (sectionNumber : Nat) : Bool :=
  (19057 ≤ sectionNumber && sectionNumber ≤ 19064) || sectionNumber == 19704
def afterRecordsReview (q : RecordsDemand) : Option Remedy.Expiry := do
  let suits := challengedDemands q
  let last ← q.unadjustedExpiration
  guard (stateRecordsClock q.affectedClock && last.valid && q.clockStartsAfter.valid &&
    q.clockStartsAfter.stamp ≤ last.stamp && !suits.isEmpty && suits.any (·.first.stamp ≤ last.stamp))
  let spans := suits.filterMap (fun s => suspensionUntil s 0 q.asOf)
  match stayedLimit q.clockStartsAfter last spans with
  | .finite d =>
    if suits.any (fun t => !paidByDate q.asOf t.last) then return .awaitsInformation
    let finals := suits.filterMap (·.last)
    return .finite (finals.foldl (fun latest finalDay => Remedy.laterDate latest (plusDays 90 finalDay)) d)
  | other => return other
def recordsLitigationRows (on : Bool) (q : RecordsDemand) :=
  let served := on && demandServed q
  let sent := on && noncomplianceSent q
  let clock := served && !(challengedDemands q).isEmpty && stateRecordsClock q.affectedClock
  let cutoff := fun (active quash : Bool) => [clause active False (Effect.deadline ((reviewRecordsBy quash q).getD q.asOf))]
  [directRow served "May move to quash by this date. FTB may seek to compel compliance." ++ cutoff served true,
   directRow sent "Seek review of noncompliance by this date." ++ cutoff sent false ++
     directRow (sent && reviewForeclosed q) "Determination binding and unreviewable if no timely case.",
   directRow served "Superior courts of Los Angeles, Sacramento, San Diego or San Francisco. Orders final and appealable." ++
     directRow (served && recordsCourt q) q.county,
   directRow clock "Suspend the affected assessment or prosecution period through proceedings and appeals. At least 90 days after final determination." ++
     [clause clock False (limitEffect (afterRecordsReview q))]]
def recordsSummonsExample : RecordsDemand :=
  ⟨⟨2025,7,9⟩,some ⟨2025,1,3⟩,false,false,false,some ⟨2025,3,1⟩,false,true,true,
    "San Francisco",none,some ⟨⟨2025,5,30⟩,some ⟨2025,6,1⟩⟩,19057,⟨2021,6,1⟩,some ⟨2025,6,1⟩⟩
theorem records_challenge_includes_day_ninety :
    let q := recordsSummonsExample
    !reviewForeclosed q ∧ (timelyRecordsSuit false q).isSome ∧
    reviewForeclosed {q with complianceCaseIncludingAppeals := some ⟨⟨2025,5,31⟩,none⟩} ∧
    afterRecordsReview q = some (.finite ⟨2025,8,30⟩) := by decide +kernel
end TaxLaw.StateProcedureLaw
