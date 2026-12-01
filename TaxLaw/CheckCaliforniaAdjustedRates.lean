import TaxLaw.CheckCaliforniaSimpleRates
import TaxLaw.CheckCaliforniaFinality
import TaxLaw.BusinessDays

namespace TaxLaw.CheckCalifornia
open Lean California StatutoryCheck

inductive CorporateStatus where
  | cCorporation | otherCorporation | noncorporate
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ChargeBasis where
  | taxUnderpayment | taxOverpayment | addition19136 | addition19142
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ChargeSource where
  | revenuePart (num : String) | governmentTitle (num : Nat) | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive HotNoticeKind where
  | proposedDeficiency | noticeAndDemand | taxAssessmentOutsideDeficiencyProcedures | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure PeriodNotice where
  kind : HotNoticeKind
  issuedOrSent : Date
  withdrawn : Bool
  taxAloneShownCents : Nat
  amountDueShownCents : Nat
  /-- Payments credited against this demand, with day 0 the day of the notice. -/
  payments : List (Int × Nat)
  deriving Repr, ToJson, FromJson

structure AdjustedRateQuery where
  onDay : Date
  taxpayer : CorporateStatus
  basis : ChargeBasis
  source : ChargeSource
  incorporatedComputationSections : List String
  /-- Same tax period or elected combined return, principal only. -/
  totalTaxRequired : Nat
  timelyPaidOrCreditedTax : Nat
  balancesForThisPeriodSettledByJanuary31_1992 : Bool
  periodNotices : List PeriodNotice
  deriving Repr, ToJson, FromJson

def afterNotice (d : Date) (settled1992 : Bool) (n : PeriodNotice) : Bool :=
  (n.kind == .proposedDeficiency || n.kind == .noticeAndDemand) &&
    !n.withdrawn && (!settled1992 || n.issuedOrSent.year ≥ 1992) &&
    n.taxAloneShownCents > 10000000 &&
    civilDay n.issuedOrSent + 30 < civilDay d &&
    paidThrough 30 n.payments - paidThrough (-1) n.payments < n.amountDueShownCents

def pastApplicableDate (d : Date) (settled1992 : Bool) (n : PeriodNotice) : Prop :=
  (n.kind = .proposedDeficiency ∨ n.kind = .noticeAndDemand) ∧
    100000*100 < n.taxAloneShownCents ∧ ¬n.withdrawn ∧ (n.issuedOrSent.year < 1992 → ¬settled1992) ∧
    civilDay d > civilDay n.issuedOrSent + 30 ∧
    ∃ a b, paymentLedger (-1) n.payments a ∧ paymentLedger 30 n.payments b ∧
      b - a < n.amountDueShownCents

theorem pastApplicableDate_agrees (d : Date) (s : Bool) (n : PeriodNotice) :
    afterNotice d s n = true ↔ pastApplicableDate d s n := by
  unfold afterNotice pastApplicableDate
  cases n.kind <;> simp [← paid_agrees] <;> grind

def increase (x : AdjustedRateQuery) : Bool :=
  x.basis == .taxUnderpayment && x.taxpayer == .cCorporation &&
    x.totalTaxRequired - x.timelyPaidOrCreditedTax > 10000000 &&
    x.periodNotices.any (afterNotice x.onDay x.balancesForThisPeriodSettledByJanuary31_1992)

def largeUnpaid (x : AdjustedRateQuery) : Prop :=
  x.taxpayer = .cCorporation ∧ x.timelyPaidOrCreditedTax + 100000*100 < x.totalTaxRequired ∧
    x.basis = .taxUnderpayment ∧
    ∃ n ∈ x.periodNotices, pastApplicableDate x.onDay x.balancesForThisPeriodSettledByJanuary31_1992 n

theorem increase_agrees (x : AdjustedRateQuery) : increase x = true ↔ largeUnpaid x := by
  simp [increase,largeUnpaid,pastApplicableDate_agrees]; grind

/-- IRC §6621(c)(2)(B)(i) also describes nondeficiency letters. If one
    would change this day's rate, establish its effect under §19521(c)(1)
    before assessing interest. An independent qualifying demand suffices. -/
def includeOtherAssessments (x : AdjustedRateQuery) : AdjustedRateQuery :=
  {x with periodNotices := x.periodNotices.map fun n =>
    if n.kind == .taxAssessmentOutsideDeficiencyProcedures then {n with kind := .noticeAndDemand} else n}

def rateNoticeInfo :=
  "Verify accrual dates, assessed amounts and the effect of a nondeficiency letter under RTC 19521(c)(1)."

def incorporated (x : AdjustedRateQuery) : Bool :=
  x.incorporatedComputationSections.contains "19521" ||
    [ChargeSource.revenuePart "10",.revenuePart "10.2",.revenuePart "11",.revenuePart "32",.governmentTitle 25].contains x.source

def daily (x : AdjustedRateQuery) : Prop :=
  x.basis ≠ .addition19136 ∧ x.basis ≠ .addition19142 ∧
    (x.source = .revenuePart "10.2" ∨ x.source = .revenuePart "10" ∨ x.source = .revenuePart "11" ∨
      x.source = .revenuePart "32" ∨ x.source = .governmentTitle 25 ∨ "19521" ∈ x.incorporatedComputationSections)

def adjustedBase (month : Nat) (corporateCredit : Bool) : Nat :=
  if corporateCredit then min 5 (wholePercent (auctionYield2025 month)) else federalBase2025 month

def ordinaryAnnual (m : Nat) (corporate : Bool) (pct : Nat) : Prop :=
  (corporate ∧ ∃ bill, nearestPercent (if m < 7 then 5383 else 4309) bill ∧
     ((bill > 5 ∧ pct = 5) ∨ (bill ≤ 5 ∧ pct = bill))) ∨
  (¬corporate ∧ ((m < 7 ∧ pct = 8) ∨ (7 ≤ m ∧ pct = 7)))

theorem adjustedBase_agrees (m : Nat) (corporate : Bool) (pct : Nat) :
    adjustedBase m corporate = pct ↔ ordinaryAnnual m corporate pct := by
  simp [adjustedBase,ordinaryAnnual,auctionYield2025,federalBase2025,← rounding_agrees]; grind

structure AdjustedRates where
  annualPercent : Nat
  largeCorporateIncreasePoints : Nat
  compoundDailyUnder19521 : Bool
  federalOverlapEliminationApplies : Bool
  deriving Repr, DecidableEq, ToJson

def ftbRateRun (x : AdjustedRateQuery) : Outcome AdjustedRates :=
  let credit := x.taxpayer != .noncorporate && x.basis == .taxOverpayment
  let points := if increase x then 2 else 0
  let compound := incorporated x && x.basis != .addition19136 && x.basis != .addition19142
  let notices := x.periodNotices.all (fun n => n.issuedOrSent.valid && n.taxAloneShownCents ≤ n.amountDueShownCents)
  recordWhen (x.onDay.year == 2025)
    (x.onDay.valid && notices && (increase x || !increase (includeOtherAssessments x))) rateNoticeInfo
    ⟨adjustedBase x.onDay.month credit + points, points, compound, false⟩

def ftbRateLaw (x : AdjustedRateQuery) : Outcome AdjustedRates → Prop :=
  recordLaw (x.onDay.year = 2025)
    (x.onDay.valid ∧ (∀ n ∈ x.periodNotices, n.issuedOrSent.valid ∧ n.amountDueShownCents ≥ n.taxAloneShownCents) ∧
     (largeUnpaid (includeOtherAssessments x) → largeUnpaid x))
    rateNoticeInfo fun r =>
      let corporate := x.basis = .taxOverpayment ∧ x.taxpayer ≠ .noncorporate
      (∃ base, ordinaryAnnual x.onDay.month (decide corporate) base ∧
        base + r.largeCorporateIncreasePoints = r.annualPercent) ∧
      ((largeUnpaid x ∧ r.largeCorporateIncreasePoints = 2) ∨
        (¬largeUnpaid x ∧ r.largeCorporateIncreasePoints = 0)) ∧
      (r.compoundDailyUnder19521 ↔ daily x) ∧ ¬r.federalOverlapEliminationApplies

theorem ftbRate_agrees (x : AdjustedRateQuery) (y : Outcome AdjustedRates) :
    ftbRateRun x = y ↔ ftbRateLaw x y := by
  apply record_agrees
  · simp
  · simp [← increase_agrees]; grind
  · rintro ⟨n,d,a,b⟩
    have cc : (x.taxpayer != .noncorporate && x.basis == .taxOverpayment) =
        decide (x.basis = .taxOverpayment ∧ x.taxpayer ≠ .noncorporate) := by simp; grind
    rw [AdjustedRates.mk.injEq,cc,bool_equivalence _ a]
    simp [daily,incorporated,← increase_agrees,← adjustedBase_agrees]; grind

def corporateDeficiency : AdjustedRateQuery :=
  ⟨⟨2025,7,1⟩,.cCorporation,.taxUnderpayment,.revenuePart "11",[],10100000,1000,false,
    [⟨.proposedDeficiency,⟨2025,5,31⟩,false,10099000,10099000,[]⟩]⟩

def ftbRate : Rule := rule ftbRateLaw ftbRateRun ftbRate_agrees corporateDeficiency

theorem penalty_threshold_and_first_increased_day :
    let x := corporateDeficiency
    ftbRateRun x = .ordinary ⟨9,2,true,false⟩ ∧
    ftbRateRun {x with onDay := ⟨2025,6,30⟩} = .ordinary ⟨8,0,true,false⟩ ∧
    ftbRateRun {x with basis := .addition19142} = .ordinary ⟨7,0,false,false⟩ ∧
    ftbRateRun {x with basis := .taxOverpayment} = .ordinary ⟨4,0,true,false⟩ ∧
    ftbRateRun {x with
      periodNotices := x.periodNotices.map (fun n => {n with kind := .taxAssessmentOutsideDeficiencyProcedures})}
      = .needs rateNoticeInfo ∧
    increase {x with timelyPaidOrCreditedTax := 100000} = false ∧
    increase {x with periodNotices := x.periodNotices.map (fun n => {n with payments := [(30,10099000)]})} =
      false := by decide +kernel

end TaxLaw.CheckCalifornia
