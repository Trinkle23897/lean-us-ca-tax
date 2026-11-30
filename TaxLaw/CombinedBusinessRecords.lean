import TaxLaw.RecordsDemandConsequences
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive CombinedIssue where
  | components | businessClassification | apportionment | foreignAttribution | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure RecordAffiliates where
  bothCorporations : Bool
  greatestDirectOrIndirectStockControlEitherBP : Nat
  commonVotingControlFirstBP : Nat
  commonVotingControlSecondBP : Nat
  deriving Repr, ToJson, FromJson
def relatedRecords (c : RecordAffiliates) :=
  c.bothCorporations && (c.greatestDirectOrIndirectStockControlEitherBP > 5000 ||
    (c.commonVotingControlFirstBP > 5000 && c.commonVotingControlSecondBP > 5000))
structure CombinedRecordInquiry where
  taxpayer25101OrElection25110 : Bool
  yearBegan : Date
  corporation : Bool
  relevantIssue : CombinedIssue
  normalOrExtendedReturnDue : Date
  remainsAdjustableThrough : Option Date
  pendingProtestsAppealsOrSuits : List PendingPeriod
  affiliations : RecordAffiliates
  requiredRecordsNotMaintainedBySelfOrAnother : Bool
  default : ContinuingDefault
  willful : Bool
  regulationsAdopted : Option Date
  demand : RecordsDemand
  deriving Repr, ToJson, FromJson
def unitaryRecordDuty (q : CombinedRecordInquiry) :=
  q.taxpayer25101OrElection25110 && q.yearBegan.valid && q.yearBegan.year ≥ 1994 && q.relevantIssue != .other
def ordinaryRetentionUntil (q : CombinedRecordInquiry) : Option Date := do
  guard (q.normalOrExtendedReturnDue.valid && q.remainsAdjustableThrough.all Date.valid)
  return Procedure.earlier (Procedure.months q.normalOrExtendedReturnDue 96) q.remainsAdjustableThrough
def preserveRecordsOn (q : CombinedRecordInquiry) (d : Date) :=
  unitaryRecordDuty q && d.valid && q.yearBegan.stamp ≤ d.stamp &&
    ((ordinaryRetentionUntil q).any (fun t => d.stamp ≤ t.stamp) ||
     q.pendingProtestsAppealsOrSuits.any (fun p => validPendingPeriod p && proceedingPending p d))
def unitaryFailure (q : CombinedRecordInquiry) :=
  q.corporation && preserveRecordsOn q q.default.due && q.requiredRecordsNotMaintainedBySelfOrAnother
def recordExtraCap (q : CombinedRecordInquiry) : Option Nat :=
  let cutoff := Procedure.earlier ⟨1995,12,31⟩ (q.regulationsAdopted.map (fun d => Procedure.following d 1))
  if !q.willful && q.yearBegan.year ≥ 1994 && q.yearBegan.stamp < cutoff.stamp then some 50000 else none
def unitaryRecordPenalty (q : CombinedRecordInquiry) : Option Nat := do
  guard (defaultDatesOK q.default && q.regulationsAdopted.all Date.valid &&
    (ordinaryRetentionUntil q).isSome && q.pendingProtestsAppealsOrSuits.all validPendingPeriod)
  let x := defaultClock (unitaryRecordDuty q) (unitaryFailure q) q.default
  guard (!(Preparers.active x && Preparers.periods x > 5 && (recordExtraCap q).isSome && q.regulationsAdopted.isNone))
  return 100*Preparers.computed 10000 (recordExtraCap q) x
def combinedIssueRows (on : Bool) (q : CombinedRecordInquiry) :=
  let issue := fun k => on && q.relevantIssue == k
  [directRow (issue .components) "Unitary components under sections 25101 and 25110.",
   directRow (issue .businessClassification) "Business or nonbusiness income classification.",
   directRow (issue .apportionment) "Apportionment factors.",
   directRow (issue .foreignAttribution) "IRC section 882, Subpart F and similar foreign attribution issues, including IRS questionnaires."]
def combinedRecordsRows (src : String) (q : CombinedRecordInquiry) : Plan Effect :=
  let on := unitaryRecordDuty q
  let corp := on && q.corporation
  let amt := unitaryRecordPenalty q
  let active := Preparers.active (defaultClock on (unitaryFailure q) q.default)
  let related := relatedRecords q.affiliations
  let last := ordinaryRetentionUntil q
  let d := q.demand
  let discretion := corp && recordsDiscretion (unitaryFailure q) related d
  let row := directRow
  let first := [row on "Maintain records as prescribed by FTB regulations due by December 31, 1995, and make them available on request."]
  let sanctions := [
    row on "Statutory retention, relationship and record definitions.",
    row (preserveRecordsOn q q.default.asOf) "Retain while adjustment remains open up to the ordinary cutoff, or through any pending protest, Board appeal or state or federal tax suit." ++
      [clause (on && last.isSome) False (.deadline (last.getD q.normalOrExtendedReturnDue))],
    row related "Related corporations by ownership or control.",
    row on "Records include books, papers and other data.",
    [clause active False (.cents 1000000)],
    row active "Additional $10,000 per 30 days or fraction after 90 days. Special nonwillful transitional cap." ++
      [clause (active && amt.isSome) False (.cents (amt.getD 0 - 1000000)),
       clause (on && amt.isNone) False (.review "Check the default period, record requirement and regulatory adoption date.")],
    row (q.default.reasonableCauseThrough.any Date.valid) "Defer both compliance and the notice clock through the last established reasonable-cause day.",
    row (corp && brokenSubpoena d) "Discretion available regardless of enforcement proceedings.",
    row (corp && demandServed d) "Corporation summoned to produce testimony or records directly or as agent on a covered item.",
    row (corp && demandServed d && !d.quashed && !d.heldInvalid19504) "Subpoena neither quashed nor held invalid.",
    row (corp && noncomplianceSent d && !d.substantialTimelyCompliance) "Untimely substantial compliance and mailed determination.",
    row (corp && lostDocuments (unitaryFailure q) d) "Record loss causing quash or inability provides a separate ground.",
    row discretion "FTB may determine the connected items in its sole discretion using its knowledge, testimony or other information."]
  let limits := [
    row (corp && refusedAgency related d) "Required limited agency refused." ++
      row (corp && d.dulyAuthorizedOrDeemedAgent) "Persons and records produced by reason of agency subject to process only for the authorized Part 11 purpose.",
    row discretion "Appeal under sections 19045 or 19324 or recovery action under section 19382. Review limited to arbitrariness, caprice or lack of substantial evidence."]
  ⟨src,first ++ combinedIssueRows on q ++ sanctions ++ combinedIssueRows discretion q ++ limits ++ recordsLitigationRows corp d⟩
def affiliateRecords : CombinedRecordInquiry :=
  ⟨true,⟨2023,1,1⟩,true,.apportionment,⟨2024,10,15⟩,none,[],⟨true,5000,5001,5001⟩,true,
   ⟨⟨2025,1,2⟩,none,some ⟨2025,1,3⟩,none,⟨2025,7,9⟩⟩,false,none,recordsSummonsExample⟩
theorem early_cap_and_pending_records :
    let x := affiliateRecords
    let y := {x with yearBegan := ⟨1994,1,1⟩, regulationsAdopted := some ⟨1995,1,19⟩}
    recordExtraCap y = some 50000 ∧ recordExtraCap {y with yearBegan := ⟨1995,2,1⟩} = none ∧
    unitaryRecordPenalty x = some 5000000 ∧ !relatedRecords {x.affiliations with commonVotingControlSecondBP := 5000} ∧
    !preserveRecordsOn x ⟨2032,10,16⟩ ∧
    preserveRecordsOn {x with pendingProtestsAppealsOrSuits := [⟨⟨2032,9,1⟩,none⟩]} ⟨2032,10,16⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
