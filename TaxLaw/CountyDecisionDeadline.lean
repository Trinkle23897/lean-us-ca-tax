import TaxLaw.LocalAppealWindows
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive LocalReview where
  | annual (x : AnnualAppeal)
  | irregular (x : IrregularAppeal)
  | audit (x : IrregularAppeal)
  deriving Repr, ToJson, FromJson
def reviewForm : LocalReview → AppealForm
  | .annual x => x.form
  | .irregular x | .audit x => x.form
def docketEnds : LocalReview → List Date
  | .annual x => if acceptedForm x.form then filedPeriodEnds x else []
  | .irregular x =>
    let letter := if x.laOrBillResolution then none else letterAppealEnd x
    let bill := if x.laOrBillResolution || alternateBillPeriod x then billAppealEnd x else none
    if timelyIrregular x then (letter.toList ++ bill.toList).filter fun d =>
      withinAppeal x.form (effectiveAppealNotice x) (some d) else []
  | .audit x => if timelyAuditAppeal x then
      ((auditNotification x).bind (CountyEqualization.sixty x.form.closedBeforeFiveOrHoliday)).toList else []
def timelyDocket (d : LocalReview) := !(docketEnds d).isEmpty
structure DecisionCase where
  docket : LocalReview
  closingDateOfPeriodUsed : Option Date
  firstClass : Bool
  refundClaim5097 : Bool
  escape531_1OrRelatedPenalty : Bool
  pendingDuringCovid : Bool
  applicantAction1641_2 : Option Date
  mutualExtensionOnRecordThrough : Option Date
  consolidatedSameApplicantOn : Option Date
  otherApplicationExtendedThrough : Option Date
  writtenConsent : Bool
  hearing : Option Date
  determined : Option Date
  incompleteInformation : Bool
  controllingLitigationPending : Bool
  noHearingDecision : Bool
  asOf : Date
  baseYearAppeal : Bool
  boardValue : Nat
  inflationNumerator : Nat
  inflationDenominator : Nat
  deriving Repr, ToJson, FromJson
def actualDocketClose (x : DecisionCase) : Option Date :=
  let dates := docketEnds x.docket
  match x.closingDateOfPeriodUsed with
  | some d => if dates.contains d then some d else none
  | none => dates.head?.filter (fun d => dates.all (· == d))
def enhanced2021 (pending : Bool) (ordinary : Date) :=
  pending && ordinary.stamp ≥ 20200304 && ordinary.stamp ≤ 20211231
def filedClock (x : DecisionCase) := Procedure.months (appealFiling (reviewForm x.docket)) 24
def ordinaryClock (x : DecisionCase) :=
  let d := filedClock x
  let adjusted := if enhanced2021 x.pendingDuringCovid d then Date.mk 2021 12 31 else d
  if x.applicantAction1641_2.any (fun a => DefaultSale.noticeWindow 0 90 a adjusted)
    then California.Statute.plusDays 90 adjusted else adjusted
def firstExtension (x : DecisionCase) :=
  OwnerRedemption.laterDate (ordinaryClock x) (x.mutualExtensionOnRecordThrough.getD (ordinaryClock x))
def joinedAppeals (x : DecisionCase) :=
  x.otherApplicationExtendedThrough.isSome && x.consolidatedSameApplicantOn.any (fun c =>
    c.stamp ≤ x.asOf.stamp && (x.writtenConsent ||
      (c.stamp ≤ (ordinaryClock x).stamp && c.stamp ≤ (firstExtension x).stamp)))
def decisionClock (x : DecisionCase) :=
  let first := firstExtension x
  if joinedAppeals x then OwnerRedemption.laterDate first (x.otherApplicationExtendedThrough.getD first) else first
def missedDecision (x : DecisionCase) :=
  let due := decisionClock x
  timelyDocket x.docket && !x.escape531_1OrRelatedPenalty && x.asOf.stamp>due.stamp &&
    !x.hearing.any (fun d => d.stamp≤due.stamp) && !x.determined.any (fun d => d.stamp≤due.stamp) &&
    !x.incompleteInformation && !x.controllingLitigationPending
def enrollOpinion (x : DecisionCase) :=
  missedDecision x && (actualDocketClose x).any (fun endDate => x.asOf.stamp>(Procedure.months endDate 24).stamp)
def decisionClockRows (src : String) (x : DecisionCase) : Plan RegionalEffect :=
  let f := reviewForm x.docket
  let year := x.asOf.year
  let meeting := fun ok month week => startsOn ok (nthMondayOnRoll year month week) ++
    regionalRow ok "Meet periodically until local equalization disposed of."
  let stop := actualDocketClose x
  let eligible := timelyDocket x.docket && !x.escape531_1OrRelatedPenalty
  let due := decisionClock x
  let last := Procedure.months (stop.getD x.asOf) 24
  let ready := enrollOpinion x
  let base := ready && x.baseYearAppeal
  let done := x.determined.any (fun d => d.stamp≤x.asOf.stamp)
  let partialAction := x.hearing.any (fun d => d.stamp≤due.stamp) != x.determined.any (fun d => d.stamp≤due.stamp)
  let covid := eligible && enhanced2021 x.pendingDuringCovid (filedClock x)
  let amount := f.opinionCents.getD 0
  ⟨src,[meeting x.firstClass 9 4, meeting (!x.firstClass) 7 3,
    regionalRow (eligible && x.refundClaim5097) "Also sufficient 5097 refund claim.",
    regionalRow x.escape531_1OrRelatedPenalty "No board jurisdiction over 531.1 escape or penalty.",
    dueOn eligible due ++ regionalRow (missedDecision x) "Tax covered years at applicant opinion." ++
      seek (eligible && x.asOf.stamp>due.stamp && partialAction) "Check consequences of partial performance and Rule 309.",
    deadlineOptionRow (eligible && x.mutualExtensionOnRecordThrough.isSome) x.mutualExtensionOnRecordThrough,
    regionalRow (eligible && joinedAppeals x) "Consolidated with extended case.",
    regionalRow (x.incompleteInformation || x.controllingLitigationPending) "Default exception. Check timely Rule 309 notice and duration." ++
      seek (eligible && stop.isNone) "Identify which applicable filing period to use for enrollment." ++
      startsOn (eligible && stop.isSome) (California.Statute.plusDays 1 last),
    regionalAmount (base && !done) amount ++
      regionalRow base "Hold through final determination. Prior increases or escapes limited to purchase, ownership change, construction and inflation." ++
      regionalRow (base && done) "Enter inflation-adjusted board value in determination fiscal year." ++
      measured (base && done && x.inflationDenominator>0) ((x.boardValue : Rat)*x.inflationNumerator/x.inflationDenominator) ++
      seek (base && done && x.inflationDenominator == 0) "Verify inflation factor.",
    regionalAmount (ready && !x.baseYearAppeal) amount,
    regionalRow (eligible && x.noHearingDecision) "Notify applicant in writing of missed hearing and opinion rule absent extension or consolidation.",
    dueOn covid ⟨2021,12,31⟩,parcelTest covid]⟩
def delayedBoard : DecisionCase :=
  ⟨.annual regularExample,none,false,true,false,false,none,none,none,none,false,none,none,false,false,
   true,⟨2027,11,1⟩,true,68000000,102,100⟩
theorem delay_two_clocks :
    missedDecision {delayedBoard with asOf := ⟨2027,10,16⟩} = true ∧
    enrollOpinion {delayedBoard with asOf := ⟨2027,10,16⟩} = false ∧
    enrollOpinion delayedBoard = true ∧
    enrollOpinion {delayedBoard with applicantAction1641_2 := some ⟨2027,10,1⟩} = false := by decide +kernel

structure HearingIssue where
  docket : LocalReview
  ownershipOrConstruction : Bool
  appealsBoard : Bool
  supervisorsOrdinance : Bool
  penaltySection : Nat
  deriving Repr, ToJson, FromJson
def issueHearingRows (src : String) (x : HearingIssue) : Plan RegionalEffect :=
  let timely := timelyDocket x.docket
  let main := timely && x.ownershipOrConstruction
  ⟨src,[regionalRow main "County board hears ownership change or new construction.",
    regionalRow (main && x.appealsBoard && x.supervisorsOrdinance) "Supervisors sit as board on this issue.",
    regionalRow x.ownershipOrConstruction "Existing trial de novo rights on the legal issue preserved.",
    regionalRow (timely && [463,482,504].contains x.penaltySection) "Hear penalty even when other issues settled or only penalty contested."]⟩
structure AppealIdentity where
  applicant : Nat
  relief : Nat
  property : Nat
  year : Nat
  deriving Repr, DecidableEq, ToJson, FromJson
def duplicateAppealRows (src : String) (x : AppealIdentity × List AppealIdentity × Bool) : Plan RegionalEffect :=
  let duplicate := x.2.1.contains x.1 && !x.2.2
  ⟨src,[regionalRow duplicate "Clerk may accept first application only and reject this duplicate.",
    regionalRow duplicate "Earlier filing for same applicant, relief, property and year, without amendment."]⟩
end TaxLaw.StateProcedureLaw
