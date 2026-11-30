import TaxLaw.LocalAppealWindows
import TaxLaw.CentralEscapeAdjustments
import TaxLaw.EscapeDates
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

structure ProposedEscape where
  deliveredOrMailed : Date
  correctHeadingAndTaxpayer : Bool
  taxYearsAndAmounts : List (Nat × Nat)
  assessorPhone : Bool
  deriving Repr, ToJson, FromJson
def validProposal (y : Nat) (p : ProposedEscape) :=
  p.deliveredOrMailed.valid && p.correctHeadingAndTaxpayer && p.assessorPhone &&
    p.taxYearsAndAmounts.any (fun a => a.1==y)
structure RollingEscape where
  appeal : IrregularAppeal
  changeOwnershipOrControl : Bool
  required503 : Bool
  required504 : Bool
  omitted480_1Or480_2 : Bool
  deedUnfiledAtOwnershipChange : Bool
  untimely480Or480_3 : Bool
  formerlyExemptTrust214_18Taxable : Option Date
  exception531_7cOr532_2 : Bool
  waiversChronological : List (Date × Date)
  proposals : List ProposedEscape
  onBoeForm : Bool
  informalReviewAndAppealAdvice : Bool
  appealClockAdvice : Bool
  reductionRequirements : Bool
  billAppealAndClockAdvice : Bool
  enteringRollRatePpm : Nat
  historicalRatePpm : Nat
  deriving Repr, ToJson, FromJson
def chargeYear (p : RollingEscape) := p.appeal.shouldEnrollYear
def omittedPeriod (x : RollingEscape) : EscapeRoll.Period :=
  ⟨chargeYear x,x.formerlyExemptTrust214_18Taxable,x.changeOwnershipOrControl,x.required503,
    x.omitted480_1Or480_2,x.required504,x.deedUnfiledAtOwnershipChange && x.untimely480Or480_3⟩
def firstLocalNotice (x : RollingEscape) : Option Date :=
  let complete := x.proposals.filter (validProposal (chargeYear x))
  complete.foldl (fun d p => CountyEqualization.earlier d (some p.deliveredOrMailed)) none
def normalLocalLimit (x : RollingEscape) : Option Date :=
  if x.exception531_7cOr532_2 then none else
  match EscapeRoll.limitation (omittedPeriod x) with
  | .nominal d => some d
  | .allAffectedYears => none
def localEscapedLimits (x : RollingEscape) : Option (Date × Option Date) := do
  let d ← normalLocalLimit x
  let w := x.waiversChronological
  match firstLocalNotice x with
  | none => return (writtenWaiverEnd d w,none)
  | some first =>
    let onTime := fun (p : Date × Date) => decide (p.1.stamp≤first.stamp)
    let atNotice := writtenWaiverEnd d (w.filter onTime)
    let adjusted := EscapeRoll.adjusted atNotice first
    return (writtenWaiverEnd adjusted (w.filter (fun p => !onTime p)),
      if adjusted==atNotice then none else some adjusted)
def fullAssessmentLetter (x : RollingEscape) :=
  x.onBoeForm && x.appeal.letter.isSome && x.informalReviewAndAppealAdvice &&
    (x.appeal.laOrBillResolution || x.appealClockAdvice) && x.reductionRequirements
def effectiveEscapedOn (x : RollingEscape) : Option Date :=
  let a := x.appeal
  let valid := fun (d : Date) => d.valid && a.assessed.stamp≤d.stamp
  let ordinary := if fullAssessmentLetter x then a.personalOrOfficialAddressUsNotice.filter valid else none
  let bill := if a.laOrBillResolution && a.bill.isSome && x.billAppealAndClockAdvice then a.receivedBill.filter valid else none
  CountyEqualization.earlier ordinary bill
def escapeMadeOn (x : RollingEscape) : Option Date := do
  let given ← effectiveEscapedOn x
  let roll := x.appeal.assessed
  let within60 := fun (d : Date) => CountyEqualization.within given d (plusDays 60 d)
  if within60 roll || (localEscapedLimits x).any (fun d => within60 d.1) then return roll
  return given
def timelyLocalEscape (x : RollingEscape) :=
  let a := x.appeal
  let entry := a.assessed
  let waited := (firstLocalNotice x).any (fun d => (plusDays 10 d).stamp≤entry.stamp)
  let article := (a.reason == .escaped531 && waited) || a.reason == .arbitrary501
  entry.valid && article && (escapeMadeOn x).any (fun d =>
    (localEscapedLimits x).all (fun limit => d.stamp≤limit.1.stamp))
def rollRate (y entryYear current historical : Nat) : Rat :=
  if y≥entryYear then current else (historical : Rat)/(if y<1981 then 4 else 1)
def localClockRows (src : String) (x : RollingEscape) : Plan RegionalEffect :=
  let year := chargeYear x
  let proposal := firstLocalNotice x
  let a := x.appeal
  let made := escapeMadeOn x
  let notice := effectiveEscapedOn x
  let limits := localEscapedLimits x
  let every := (normalLocalLimit x).isNone
  let trust := !every && x.formerlyExemptTrust214_18Taxable.isSome
  let long := !every && !trust
  let unrecorded := (omittedPeriod x).unrecordedOwnershipUntimely480Or480Point3
  let nominal := fun b => deadlineOptionRow b (normalLocalLimit x)
  let first := fun (d : Option Date) => startsOn d.isSome (d.getD a.assessed)
  let bill := a.laOrBillResolution
  match src with
  | "531.8" => ⟨src,[first (proposal.map (plusDays 10)) ++
      regionalRow proposal.isNone "Enrollment blocked until proper proposal with prominent heading and ten days.",
      parcelTest proposal.isSome,regionalRow true "List proposed amounts separately by tax year." ++
      (x.proposals.filter (validProposal year)).flatMap (fun p => p.taxYearsAndAmounts.flatMap (fun v => regionalAmount (v.1==year) v.2)),
      regionalRow true "Give assessor office telephone number."]⟩
  | "532" => ⟨src,[nominal (long && !(x.required504 || unrecorded)),
      nominal (long && x.required504),nominal (long && unrecorded),
      regionalRow (every && !x.exception531_7cOr532_2) "Assess every affected year." ++
        regionalRow x.exception531_7cOr532_2 "Specific escape exception overrides ordinary limitations.",
      nominal trust,regionalRow true "Year from lien date until next lien date for same agency under 118."]⟩
  | "532.1" =>
    let refund := limits.bind (·.2)
    ⟨src,[regionalRow limits.isSome "Final assessment limit including timely bilateral written agreements and first notice." ++
        deadlineOptionRow limits.isSome (limits.map (·.1)),
      deadlineOptionRow refund.isSome refund ++ regionalRow refund.isSome "Extend same-year assessment and refund windows to at least this date. No renewal by later notices."]⟩
  | _ => ⟨src,[ppmRow true (rollRate year a.assessed.year x.enteringRollRatePpm x.historicalRatePpm),
      regionalRow notice.isNone "Ineffective pending proper notification." ++ first notice ++
        regionalRow made.isSome "Date deemed made under 532." ++ first made ++
        regionalRow (timelyLocalEscape x) "Notice, waiting period and assessment limitation satisfied.",
      parcelTest (fullAssessmentLetter x),parcelTest a.letter.isSome,
      deadlineOptionRow (!bill && notice.isSome) (letterAppealEnd a) ++
        regionalRow (!bill) "Advise informal review, appeal and 60-day outside-regular-assessment clock.",
      deadlineOptionRow (bill && notice.isSome) (billAppealEnd a) ++
        regionalRow (bill && x.billAppealAndClockAdvice && a.receivedBill.isSome) "Advisory bill received as outside-period notice.",
      parcelTest x.reductionRequirements,parcelTest x.onBoeForm,
      regionalRow true "531.8 proposal cannot substitute for assessment notice."]⟩
def assessedOmission : RollingEscape :=
  let a := {irregularExample with
    reason := .escaped531, shouldEnrollYear := 2021, assessed := ⟨2025,9,2⟩}
  ⟨a,false,false,false,false,false,false,none,false,[],
   [⟨⟨2025,6,4⟩,true,[(2021,520000)],true⟩,⟨⟨2025,8,30⟩,true,[(2021,520000)],true⟩],
   false,false,false,false,true,11000,10500⟩
theorem second_local_proposal_and_notice :
    localEscapedLimits assessedOmission = some (⟨2025,9,2⟩,some ⟨2025,9,2⟩) ∧
    timelyLocalEscape assessedOmission = true ∧
    timelyLocalEscape {assessedOmission with billAppealAndClockAdvice := false} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
