import TaxLaw.ReviewEvidence
import TaxLaw.ReportingYearPenalties
import TaxLaw.BusinessDays

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)
open BusinessCreditsLaw (DocumentErrors reportingCash withholdingDefect returnDefect reportingMethods)

structure IndividualError where
  reportedCents : Int
  correctCents : Int
  isWithholding : Bool
  deriving Repr, ToJson, FromJson

def smallEntry (e : IndividualError) :=
  decide ((e.reportedCents-e.correctCents).natAbs ≤ if e.isWithholding then 2500 else 10000)

-- Receipt dates incorporate section 7502. Revocation is the latest
-- properly delivered revocation covering this statement and account.
structure PayeeOverride where
  statementDue : Date
  furnished : Option Date
  received : Date
  writtenWithRequiredIdentities : Bool
  notifiedAlternativeUsedCorrectly : Bool
  includesStatementAndAccount : Bool
  alterationProhibited : Bool
  revoked : Option Date
  legalHolidays : List Date
  deriving Repr, ToJson, FromJson

def overrideDeadline (p : PayeeOverride) : Option Date :=
  let october : Date := ⟨p.statementDue.year,10,15⟩
  let extended := California.Statute.plusDays 30 p.statementDue
  Returns.following (if october.stamp < extended.stamp then extended else october) p.legalHolidays

def correctionDeadline (p : PayeeOverride) : Option Date :=
  Returns.following (California.Statute.plusDays 30 p.received) p.legalHolidays

def activeOverride (p : PayeeOverride) :=
  let revoked := p.revoked.any fun d =>
    p.received.stamp ≤ d.stamp && (d.stamp < p.statementDue.stamp || p.furnished.any (fun t => d.stamp < t.stamp))
  (overrideDeadline p).any (fun d => p.received.stamp ≤ d.stamp) && p.includesStatementAndAccount &&
    (p.writtenWithRequiredIdentities || p.notifiedAlternativeUsedCorrectly) &&
    !p.alterationProhibited && !revoked

structure ReportReview where
  item : DocumentErrors
  amounts : Option (List IndividualError)
  election : Option PayeeOverride
  correspondingCorrectionRequired : Bool
  correspondingCorrection : Option Date
  deriving Repr, ToJson, FromJson

def smallReportAmounts (q : ReportReview) : Option Bool := do
  if q.item.disregard || q.item.late || !q.item.incorrect || !q.item.amountOnly ||
    q.item.onlyElectronicMethod then return false
  let errors ← q.amounts
  guard (errors.any (fun e => e.reportedCents != e.correctCents))
  return errors.all smallEntry

def hasValidReportDates (q : ReportReview) :=
  q.item.dueWithExtension.valid && q.item.corrected.all Date.valid &&
    q.correspondingCorrection.all Date.valid && q.election.all (fun p =>
      p.statementDue.valid && p.received.valid && p.furnished.all Date.valid && p.revoked.all Date.valid &&
      p.legalHolidays.all Date.valid && (overrideDeadline p).isSome && (correctionDeadline p).isSome)

def deMinimisProtection (q : ReportReview) : Option Bool := do
  guard (hasValidReportDates q)
  let small ← smallReportAmounts q
  return small && !q.election.any activeOverride

def correctionRelief (q : ReportReview) :=
  hasValidReportDates q && smallReportAmounts q == some true && q.election.any (fun p =>
    let corrected (d : Date) :=
      p.received.stamp ≤ d.stamp && (correctionDeadline p).any (fun endDay => d.stamp ≤ endDay.stamp)
    activeOverride p && q.item.corrected.any corrected &&
      (!q.correspondingCorrectionRequired || q.correspondingCorrection.any corrected))

-- Reuse the annual schedule's return classification. No netting of errors
-- between entries, and no amount safe harbor for intentional disregard.
def reportFaultCount (recipient : Bool) (q : ReportReview) : Option Nat := do
  guard ((reportingMethods recipient).contains q.item.duty && q.item.count ≥ q.item.allocatedMediaException &&
    !(q.item.reasonableNonwillful && q.item.disregard))
  let safe ← deMinimisProtection q
  let f := returnDefect recipient q.item
  return Preparers.chargeable {f with
    timelyAllButAmountErrors := safe
    maximumSingleErrorCents := 0
    maximumSingleWithholdingErrorCents := 0
    electedCorrectionOrException := !safe
    reasonableCauseNotWillful := f.reasonableCauseNotWillful || correctionRelief q}

def reportReviewTerms (recipient : Bool) (q : ReportReview) : List (Norm Effect) :=
  let count := reportFaultCount recipient q
  let safe := deMinimisProtection q
  let dates := hasValidReportDates q
  let election := q.election.any activeOverride
  [clause True False (.right "Treasury may issue necessary anti-abuse limits on the de minimis error safe harbor."),
   clause q.item.disregard False (.barred "Safe harbor for intentional disregard."),
   clause (q.election.isSome && dates) False (.duty "Keep material payee election, revocation and notification records."),
   clause (q.election.isSome && dates) False (.date ((q.election.bind overrideDeadline).getD q.item.dueWithExtension)),
   clause (dates && election) False (.date ((q.election.bind correctionDeadline).getD q.item.dueWithExtension)),
   clause (dates && election) False (.barred "De minimis exception for amounts covered by the payee election."),
   clause (safe == some true) False (.right "No correction required for this reporting penalty. Withholding obligations apply separately."),
   clause (correctionRelief q) False (.right "Section 301.6724-1(h) timely correction relief."),
   clause count.isNone False (.missing "Covered report type, consistent dates and amounts for each erroneous entry."),
   clause count.isSome False (.units "chargeable failures before annual allocations" (count.getD 0))]

def cashReportingReview : ReportReview := ⟨reportingCash,none,none,false,none⟩
def antiabuseReturns (recipient : Bool) : Rule := rule (reportReviewTerms recipient) cashReportingReview

def statementAtLimit : ReportReview :=
  ⟨withholdingDefect false,some [⟨10000,0,false⟩,⟨0,2500,true⟩],none,true,none⟩
def electionAtLimit : PayeeOverride :=
  ⟨⟨2026,2,2⟩,some ⟨2026,1,31⟩,⟨2026,10,15⟩,true,false,true,false,none,[]⟩

theorem report_errors_and_override :
    let s := statementAtLimit
    let e := {s with election := some electionAtLimit}
    reportFaultCount false cashReportingReview = some 1 ∧
    reportFaultCount true s = some 0 ∧
    reportFaultCount false {s with amounts := some [⟨2501,0,true⟩]} = some 11 ∧
    reportFaultCount true {s with item := {s.item with disregard := true}} = some 11 ∧
    reportFaultCount false {s with amounts := none} = none ∧
    reportFaultCount true e = some 11 ∧
    reportFaultCount false {e with election := some {electionAtLimit with received := ⟨2026,10,16⟩}} = some 0 :=
  by decide +kernel

theorem both_required_corrections :
    let s := {statementAtLimit with
      election := some electionAtLimit
      item := {statementAtLimit.item with corrected := some ⟨2026,11,14⟩}}
    reportFaultCount false s = some 11 ∧
    reportFaultCount false {s with correspondingCorrection := some ⟨2026,11,16⟩} = some 0 ∧
    reportFaultCount false {s with correspondingCorrection := some ⟨2026,11,17⟩} = some 11 :=
  by decide +kernel
end TaxLaw.ReviewCorporate
