import TaxLaw.CheckAlternatives
import TaxLaw.ChangesAfterAStateAudit
import TaxLaw.AbroadPartner

namespace TaxLaw.CheckFederalCaliforniaAdjustments
open Lean StatutoryCheck

open California (Date)
open HouseholdCreditsLaw

/-- One level audit of a partnership's 2025 return. The assessment,
    statement and filing dates may fall in later years. -/
structure Audit where
  election : FederalAndStateElection
  dates : StateAuditDates
  separateAgreement : Bool
  tieredOrIndirect : Bool
  deriving Repr, ToJson, FromJson

def required (x : Audit) : Prop :=
  x.election.subsectionCApplies ∧ x.election.adjustmentOrCorrectionFromAudit ∧
    (x.election.adjustment6225 ∨ x.election.elected6226)

def last (x : Audit) :=
  if x.tieredOrIndirect then tierDeadline x.dates else sixMonthAudit x.dates

def channel (x : Audit) (day : Date) :=
  Outcome.ordinary (day.stamp, stateChannel x.election)

def verifyAudit : Outcome (Nat × TaxChannel) :=
  .needs "Check federal assessment or statement dates, closures and any separate FTB agreement."

def report (x : Audit) :=
  if !subjectTo18622_5 x.election then .outside
  else if x.separateAgreement then verifyAudit
  else liftAnswer (last x) (channel x) verifyAudit

def DateOwed (x : Audit) (d : Date) : Prop :=
  (x.tieredOrIndirect ∧ ∃ s, x.dates.statements6226Due = some s ∧
    lastByDays s 90 x.dates.holidays = some d) ∨
  (¬x.tieredOrIndirect ∧ x.dates.final6203.valid ∧
    finalDue (some (Procedure.months x.dates.final6203 6)) x.dates.holidays = some d)

theorem report_agrees (x : Audit) (y : Outcome (Nat × TaxChannel)) :
    report x = y ↔
      (¬required x ∧ y = .outside) ∨
      (required x ∧ ((x.separateAgreement ∧ y = verifyAudit) ∨
        (¬x.separateAgreement ∧ liftLaw (DateOwed x) (channel x) verifyAudit y))) := by
  have h : subjectTo18622_5 x.election = true ↔ required x := by
    simp [subjectTo18622_5, required, and_assoc]
  have day : ∀ d, last x = some d ↔ DateOwed x d := by
    intro d
    by_cases t : x.tieredOrIndirect
    · simp [DateOwed, last, tierDeadline, t, Option.bind_eq_some_iff]
    · by_cases v : x.dates.final6203.valid <;> simp [DateOwed, last, sixMonthAudit, t, v]
  have := lift_agrees (last x) _ (channel x) verifyAudit y day
  by_cases a : subjectTo18622_5 x.election <;> by_cases b : x.separateAgreement <;>
    simp [report, ← h, a, b, ← this, eq_comm]

def audited := rule _ report report_agrees ⟨validEntityElection,reportsAfterOctober 12,false,false⟩

/-- Compare unadjusted last days. Ordinary periods and any §19316
    extension are separate so the latter cannot extend the agency date. -/
structure Refund where
  federalChangeCreatesOverpayment : Bool
  section18622_5c1PartnershipTax : Bool
  finalDetermination : Date
  latest19306Through19308 : Date
  special19316 : Option Date
  deriving Repr, ToJson, FromJson

structure Periods where
  partnershipClaims : Bool
  taxpayerOrPartnershipEnd : Nat
  ftbMayActThrough : Nat
  deriving Repr, DecidableEq, ToJson

def dates (r : Refund) :=
  r.finalDetermination.valid && r.finalDetermination.year ≥ 2002 &&
    r.latest19306Through19308.valid && r.special19316.all Date.valid

def extra (r : Refund) := (r.special19316.map Date.stamp).getD 0

def both (r : Refund) : Periods :=
  let common := max (Procedure.months r.finalDetermination 24).stamp r.latest19306Through19308.stamp
  ⟨r.section18622_5c1PartnershipTax,max common (extra r),common⟩

def Latest (x y z : Nat) : Prop := x ≤ z ∧ y ≤ z ∧ (z = x ∨ z = y)
def Claims (x : Refund) (p : Periods) : Prop :=
  p.partnershipClaims = x.section18622_5c1PartnershipTax ∧
  Latest (Procedure.months x.finalDetermination 24).stamp x.latest19306Through19308.stamp p.ftbMayActThrough ∧
  Latest (extra x) p.ftbMayActThrough p.taxpayerOrPartnershipEnd

def pending : Outcome Periods := .needs "Verify federal finality and each statutory expiration date."
def refund (r : Refund) :=
  if !r.federalChangeCreatesOverpayment then .outside
  else if dates r then .ordinary (both r)
  else pending

theorem refund_agrees (x : Refund) (y : Outcome Periods) :
    refund x = y ↔ (¬x.federalChangeCreatesOverpayment ∧ y = .outside) ∨
      (x.federalChangeCreatesOverpayment ∧
        ((¬dates x ∧ y = pending) ∨ (dates x ∧ ∃ p, Claims x p ∧ y = .ordinary p))) := by
  have h : ∀ r, both x = r ↔ Claims x r := by
    intro r
    cases r
    simp [Claims, Latest, both]
    grind
  by_cases f : x.federalChangeCreatesOverpayment <;> by_cases d : dates x <;>
    simp [refund, f, d, ← h, eq_comm]

def final2028 : Refund := ⟨true,false,⟨2028,8,4⟩,⟨2030,4,15⟩,some ⟨2031,4,15⟩⟩
def claims := rule _ refund refund_agrees final2028

/-- 2025 Form 565, foreign partner withholding. In the noncorporate
    calculation this source is the partner's full state taxable base.
    The output unit is one ten-thousandth of a cent. -/
inductive Item where
  | disposition1446f
  | allocable (partner : Withheld.Partner) (californiaECTICents : Nat)
  deriving Repr, ToJson, FromJson

structure Held where
  unitsPerTenThousandthCent : Nat
  deriving Repr, ToJson, DecidableEq

def collect : Item → Outcome Held
  | .disposition1446f => .special ⟨0⟩
  | .allocable kind n =>
    let extraTax := if kind == .individual then (n - 100000000) * 100 else 0
    .ordinary ⟨n * Withheld.partnerRate kind false + extraTax⟩

def Withholding : Item → Outcome Held → Prop
  | .disposition1446f, y => y = .special ⟨0⟩
  | .allocable .corporation n, y => y = .ordinary ⟨884*n⟩
  | .allocable .bank n, y => y = .ordinary ⟨1084*n⟩
  | .allocable .individual n, y =>
    (n ≤ 100000000 ∧ y = .ordinary ⟨1230*n⟩) ∨
    (n > 100000000 ∧ y = .ordinary ⟨1230*100000000+1330*(n-100000000)⟩)

theorem collect_agrees (x : Item) (y : Outcome Held) : collect x = y ↔ Withholding x y := by
  cases x with
  | disposition1446f => simp [collect, Withholding, eq_comm]
  | allocable who n =>
    cases who <;> simp [collect, Withholding, Withheld.partnerRate] <;> grind

def allocation := rule Withholding collect collect_agrees (.allocable .individual 100010000)

theorem later_disability_date_limited_to_claim :
    refund final2028 = .ordinary ⟨false,20310415,20300804⟩ :=
  by decide +kernel

theorem surcharge_only_on_excess :
    collect (.allocable .individual 100010000) = .ordinary ⟨123013300000⟩ ∧
    collect (.allocable .corporation 100010000) = .ordinary ⟨88408840000⟩ ∧
    collect .disposition1446f = .special ⟨0⟩ :=
  by decide +kernel

end TaxLaw.CheckFederalCaliforniaAdjustments
