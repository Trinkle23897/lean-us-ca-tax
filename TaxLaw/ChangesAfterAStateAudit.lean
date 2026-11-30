import TaxLaw.ReadingEveryParagraph
import TaxLaw.CaliforniaAdjustedPartners
import TaxLaw.ElectingGroupMembers
import TaxLaw.ChangeAcrossReturnYears
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open CodeConstructionLaw (GroupFacts groupTax2025)

-- The first line belongs to this partnership. The other lines enter
-- only to test the same person's annual income across group returns.
def firstGroupMills (m : GroupFacts) (permittedCreditMills : Nat) : Option Nat := do
   let year ← groupTax2025 m .partnershipSOrLLC
   let line ← year.lines.head?
   if permittedCreditMills > 1000*line.separateCreditToReview then none else
     some (line.regularMills - permittedCreditMills + 10*line.behavioralCents)

inductive GroupAdjustment where
  | qualified2025 (previous revised : GroupFacts) (permittedBeforeMills permittedAfterMills : Nat)
  | netTaxDeterminedCents (signedChange : Int)
  | factsNeeded
  deriving Repr,ToJson,FromJson

def extraGroupMills : GroupAdjustment → Option Int
 | .qualified2025 previous revised before after => do
   let old ← firstGroupMills previous before
   let updated ← firstGroupMills revised after
   some (Int.ofNat updated - Int.ofNat old)
 | .netTaxDeterminedCents change => some (10*change)
 | .factsNeeded => none

def groupOnAudit (xs : List GroupAdjustment) : Option Nat :=
  (xs.mapM extraGroupMills).map fun parts => parts.sum.toNat

structure StateAuditDates where
  final6203 : Date
  holidays : List Date
  originalReviewedReturnDue : Date
  otherReturnOrPaymentDue : Date
  additionalReturnFiled : Option Date
  timelyPaid : Bool
  -- First adequate report or return by the partnership.
  reported : Option Date
  statements6226Due : Option Date
  ordinaryRefundEnd : Date
  refundFiled : Option Date
  deriving Repr,ToJson,FromJson

def sixMonthAudit (d : StateAuditDates) :=
   if !d.final6203.valid then none
   else finalDue (some (Procedure.months d.final6203 6)) d.holidays
def tierDeadline (d : StateAuditDates) :=
   d.statements6226Due.bind (fun s => lastByDays s 90 d.holidays)

def timelyStateAudit (d : StateAuditDates) :=
   filedWithin d.final6203 (sixMonthAudit d) d.reported
def normalAuditLimit (d : StateAuditDates) := timelyStateAudit d && d.timelyPaid

-- A timely report with unpaid tax meets the specific four-year
-- condition in subdivision (f)(1). No adequate report keeps the
-- corresponding federal change open. Do not infer dates from a
-- mere IRS notification to the state.
def lastStateAudit (d : StateAuditDates) : LastDay :=
   match d.reported, sixMonthAudit d with
   | _,none => .refer
   | none,some _ => .unlimited
   | some reportDay,some due =>
     let okay := normalAuditLimit d
     if !reportDay.valid || reportDay.stamp<d.final6203.stamp ||
         (!okay && !(d.otherReturnOrPaymentDue.valid && d.additionalReturnFiled.all (·.valid))) then .refer
     else
       let last := if okay then Procedure.months reportDay 24 else
         let base := [due,d.otherReturnOrPaymentDue,d.additionalReturnFiled.getD reportDay].foldl laterListing reportDay
         Procedure.months base 48
       match finalDue (some last) d.holidays with
       | some day => .hasDate day
       | none => .refer

def limitRefund19311 (d : StateAuditDates) :=
   if !d.final6203.valid || !d.ordinaryRefundEnd.valid then none else
     finalDue (some (ReturnsData.claimUntil d.final6203 d.ordinaryRefundEnd)) d.holidays

-- Use different facts for a negotiated agreement. Its terms cannot
-- be inferred from a click requesting a departure from the federal election.
structure StateAudit where
  election : FederalAndStateElection
  approvedAgreementDisplacesStandardTerms : Bool
  administrativeRequestOrFederalRefund : Bool
  reviewYear : Nat
  rates : StateRates
  shares : List StateShare
  taxIncreasing : Bool
  directGroupChanges : List GroupAdjustment
  dates : StateAuditDates
  partnerOrEntityFailedAnyRequiredFilingOrPayment : Bool
  correctedOverstatement : Bool
  originalAdjustmentPassedThrough : Bool
  actualEntityTaxPaidCents : Nat
  requestedOverpaymentCents : Nat
  properPaymentAndReport : Bool
  otherStatePaidOnBehalf : Bool
  qualifiedStateRepresentativeInWriting : Bool
  deriving Repr,ToJson,FromJson

def standardAudit (q : StateAudit) :=
  subjectTo18622_5 q.election && !q.approvedAgreementDisplacesStandardTerms
def imposedAtEntity (q : StateAudit) :=
  standardAudit q && q.taxIncreasing && stateChannel q.election == .entity
def amountAtEntity (q : StateAudit) :=
  if imposedAtEntity q then partnershipTax q.rates q.shares else 0
def refundCeiling18622 (q : StateAudit) :=
   if standardAudit q && q.correctedOverstatement && !q.originalAdjustmentPassedThrough &&
     filedWithin q.dates.final6203 (limitRefund19311 q.dates) q.dates.refundFiled
   then min q.actualEntityTaxPaidCents q.requestedOverpaymentCents else 0

theorem refund_capped_by_actual_payment (q : StateAudit) :
    refundCeiling18622 q ≤ q.actualEntityTaxPaidCents := by
   unfold refundCeiling18622
   split <;> omega

def reportsAfterOctober (day : Nat) : StateAuditDates :=
  ⟨⟨2027,10,12⟩,[],⟨2026,3,15⟩,⟨2028,4,12⟩,none,true,some ⟨2028,4,day⟩,some ⟨2028,9,15⟩,
      ⟨2030,4,15⟩,none⟩
def caTransferCase (unitary : Bool) : StateAudit :=
  ⟨validEntityElection,false,false,2025,⟨(California.Enterprise.cRate false).toNat,1230⟩,
   [corporationReceives unitary,residenceGives],true,[],reportsAfterOctober 12,false,false,false,0,0,false,false,false⟩

theorem report_delay_changes_window :
    lastStateAudit (reportsAfterOctober 12)= .hasDate ⟨2030,4,12⟩ ∧
    lastStateAudit (reportsAfterOctober 13)= .hasDate ⟨2032,4,13⟩ ∧
    lastStateAudit {reportsAfterOctober 12 with reported:=none}= .unlimited := by decide +kernel
end TaxLaw.HouseholdCreditsLaw
