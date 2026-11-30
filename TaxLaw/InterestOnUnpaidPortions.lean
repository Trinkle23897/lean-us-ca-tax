import TaxLaw.IndividualNoticePeriod
import TaxLaw.AdjustedFranchiseRates
import TaxLaw.InterestAdjustments
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

inductive IncomeDebtKind where
  | incomeTax | estimate19025 | estimate19136
  -- §19132 here denotes the initial charge. Its monthly component
  -- must be split out under §19132(f).
  | penaltyOrAddition (sectionNumber : Nat)
  | assessableAdditionalAmount | fee19254 | monthlyPart19132
  deriving Repr, DecidableEq, ToJson, FromJson
-- For installments, credits, and partial waivers, split the principal
-- into portions with common due, payment and suspension dates.
structure TaxPortion where
  part : Nat
  kind : IncomeDebtKind
  principalCents : Nat
  chapter4DateBeforeAccelerationOrExtension : Option Date
  liabilityArose : Date
  filingDueWithExtensions : Date
  paymentExtensionOr19008Agreement : Bool
  earlyJeopardyDemand : Option Date
  demandForPortion : Option Date
  paid : Option Date
  asOf : Date
  taxpayer : AccountType
  taxUnderpaymentForPeriodCents : Nat
  noticesForRate : List RateNotice
  item : Option IncomeItemDelay
  otherStopsOnThisPortion : List PendingPeriod
  deriving Repr, ToJson, FromJson
def excludedEstimate (q : TaxPortion) := q.kind == .estimate19025 || q.kind == .estimate19136
def specialIncomeAddition (q : TaxPortion) :=
  match q.kind with
  | .penaltyOrAddition n => [19131,19132,19164].contains n
  | _ => false
def portionClass (q : TaxPortion) : Disputes.Kinds :=
  if q.kind == .incomeTax then .tax
  else if specialIncomeAddition q then .specified19131or32or64 else .otherAssessable
def paymentThrough (q : TaxPortion) := earlierDay (q.paid.getD q.asOf) q.asOf
def observedDemand (q : TaxPortion) :=
  q.demandForPortion.filter (fun d => d.stamp ≤ (paymentThrough q).stamp)
def lastPaymentDay (q : TaxPortion) :=
  let normal := (observedDemand q).filter (fun d => some d != q.earlyJeopardyDemand)
  q.chapter4DateBeforeAccelerationOrExtension.getD (earlierDay q.liabilityArose (normal.getD q.liabilityArose))
def portionPromptlyPaid (q : TaxPortion) :=
  q.paid.any (fun p => p.stamp ≤ q.asOf.stamp &&
    (observedDemand q).any (fun d => p.stamp ≤ (plusDays 15 d).stamp))
def unresolvedGrace (q : TaxPortion) :=
  q.paid.all (fun d => d.stamp > q.asOf.stamp) &&
    (observedDemand q).any (fun d => q.asOf.stamp ≤ (plusDays 15 d).stamp)
def subjectToIncomeInterest (q : TaxPortion) :=
  [10,11].contains q.part && !excludedEstimate q &&
    q.kind != .fee19254 && q.kind != .monthlyPart19132 && q.principalCents > 0
def usablePortion (q : TaxPortion) :=
  [q.liabilityArose,q.filingDueWithExtensions,q.asOf].all Date.valid &&
    [q.chapter4DateBeforeAccelerationOrExtension,q.earlyJeopardyDemand,q.demandForPortion,q.paid].all
      (fun d => d.all Date.valid) &&
    q.otherStopsOnThisPortion.all validPendingPeriod &&
    q.item.all (fun i => i.asOf == q.asOf && !delayNeedsReview i && i.exclusions.penaltySection.isNone &&
      (!i.individualPart10 || (q.part == 10 && q.taxpayer == .personal)))
def portionSegment (q : TaxPortion) : Option Remedy.Segment := do
  guard (subjectToIncomeInterest q && usablePortion q)
  let due := lastPaymentDay q
  let payment := paymentThrough q
  let classification := portionClass q
  let period :=
    match observedDemand q with
    | some d =>
      -- During an unexpired grace period show the amount if tendered
      -- today. Missing the window restores the days after demand.
      Disputes.dueDates ⟨.tax,0,due,q.filingDueWithExtensions,d,0,payment,[],true⟩ classification
    | none => match classification with
      | .tax => some ⟨due,payment⟩
      | .specified19131or32or64 => some ⟨q.filingDueWithExtensions,payment⟩
      | .otherAssessable => none
  period.filter (fun s => s.origin.stamp < s.through.stamp)
def portionStops (q : TaxPortion) :=
  let periods := (q.item.bind delayedChargePeriod).toList ++ q.otherStopsOnThisPortion
  periods.filterMap (fun p => suspensionUntil p 0 q.asOf)

-- Clip stops to [lo,hi). The existing sorted union cannot extend
-- the clipped interval, and overlapping exclusions count only once.
def daysBearingInterest (lo hi : Nat) (stops : List StopInterval) :=
  let clipped := stops.map (fun x => {x with afterLast := min hi x.afterLast})
  hi - lo - ((runSuspensions lo hi clipped).last - hi)
theorem stopped_days_never_increase_charge (lo hi : Nat) (xs : List StopInterval) :
    daysBearingInterest lo hi xs ≤ hi - lo := Nat.sub_le _ _
def splitRateDay (s : Date × Date) (atDay : Date) : List (Date × Date) :=
  if s.1.stamp < atDay.stamp && atDay.stamp < s.2.stamp then
    [(s.1,atDay),(atDay,s.2)] else [s]
def incomeDebtRate (q : TaxPortion) (d : Date) : InterestDay :=
  ⟨d,q.taxUnderpaymentForPeriodCents,q.taxpayer,false,false,true,q.noticesForRate,.published⟩
def debtSubintervals (q : TaxPortion) (s : Remedy.Segment) :=
  -- Consistent with Remedy.Segment, count the days after the due
  -- date and through payment. Convert to half-open intervals.
  let first := plusDays 1 s.origin
  let stop := plusDays 1 s.through
  let years := (List.range (s.through.year + 1 - first.year)).map (·+first.year)
  let halves := years.flatMap (fun n => [Date.mk n 1 1,Date.mk n 7 1])
  let parts := halves.map (fun start =>
    (Remedy.laterDate first start,earlierDay stop (Procedure.months start 6)))
  let initial := parts.filter (fun (a,b) => a.stamp < b.stamp)
  let rate := incomeDebtRate q first
  if !largeCase rate then initial else
    let cuts := [false,true].filterMap (fun mode => (applicableDay rate mode).map (plusDays 1))
    cuts.foldl (fun ranges cut => ranges.flatMap (fun p => splitRateDay p cut)) initial
def unpaidSpans (q : TaxPortion) : Option (List Reciprocal.Span) := do
  guard (usablePortion q)
  let some s := portionSegment q | return []
  guard (2002 ≤ (plusDays 1 s.origin).year && s.through.year ≤ 2026)
  let stops := portionStops q
  let parts := debtSubintervals q s
  guard ((parts.map (fun (a,b) => civilDay b - civilDay a)).sum == Remedy.duration s)
  parts.mapM fun (a,b) => do
    let days := daysBearingInterest (civilDay a) (civilDay b) stops
    if days == 0 then return ⟨0,0,false⟩
    let bp ← adjustedRateBP (incomeDebtRate q a)
    return ⟨days,bp,(Date.mk a.year 2 29).valid⟩
def dueInterestCents (q : TaxPortion) :=
  (unpaidSpans q).map (Reciprocal.interestCents q.principalCents)
def stateDebtRows (src : String) (q : TaxPortion) : Plan Effect :=
  let inScope := subjectToIncomeInterest q
  let valid := inScope && usablePortion q
  let tax := valid && q.kind == .incomeTax
  let specified := valid && specialIncomeAddition q
  let other := valid && !tax && !specified
  let demand := observedDemand q
  let prior := lastPaymentDay q
  let paid := paymentThrough q
  let spans := unpaidSpans q
  let days := ((spans.getD []).map (·.days)).sum
  let s := portionSegment q
  let issued := demand.isSome
  let amount := spans.map (Reciprocal.interestCents q.principalCents)
  ⟨src,[
    [clause (inScope && amount.isSome) False (.days days),
     clause (inScope && amount.isSome) False (.cents (amount.getD 0)),
     clause (inScope && amount.isNone) False (.review "Check dates, §19521 rates, large corporate notices and suspensions for interest on this portion."),
     clause (q.kind == .fee19254) False (.instruction "Section 19254(c) bars interest on the cost recovery fee."),
     clause (valid && q.paid.all (fun p => p.stamp > q.asOf.stamp)) False
       (.instruction "Amount is computed for payment on the evaluation date.")],
    [clause tax False (.deadline prior)],
    directRow (tax && q.paymentExtensionOr19008Agreement) "Ignore extensions and §19008 installment terms in setting the original due date.",
    directRow (tax && q.earlyJeopardyDemand.any (fun d => d.stamp < prior.stamp))
      "Disregard this premature jeopardy demand in setting the original due date.",
    [clause (tax && q.chapter4DateBeforeAccelerationOrExtension.isNone) False (.deadline prior)],
    directRow valid "Apply the assessment and payment rules subject to other provisions of this article.",
    directRow valid "Pay interest on demand. Assess, collect and pay as taxes. Tax references in Parts 10, 11 and 10.2 include this interest except in deficiency assessment Article 3.",
    [clause (other && s.isSome) False (.deadline (demand.getD paid)),
     clause (other && s.isNone) False (.instruction "Other assessable amounts bear interest only after missing the 15-day payment window, then from demand.")],
    [clause specified False (.instruction "Use return-based interest for §19131, §19132 or §19164 additions."),
     clause (q.kind == .monthlyPart19132) False (.instruction "Section 19132(f) exempts the monthly component from interest.")],
    [clause specified False (.deadline q.filingDueWithExtensions)],
    [clause specified False (.deadline paid)],
    [clause (valid && issued) False (.deadline (plusDays 15 (demand.getD paid))),
     clause (valid && portionPromptlyPaid q) False (.instruction "Remove post-demand interest on the promptly paid portion."),
     clause (valid && unresolvedGrace q) False (.instruction "Prompt payment remains possible. Recompute from demand if the window expires unpaid.")],
    directRow (excludedEstimate q) "Estimated-tax failure under §19025 or §19136 falls outside this article."]⟩
def shortIncomeArrear : TaxPortion :=
  ⟨10,.incomeTax,36500,some ⟨2025,6,29⟩,⟨2025,6,29⟩,⟨2025,7,1⟩,
    true,none,none,some ⟨2025,7,1⟩,⟨2025,8,10⟩,.personal,36500,[],none,[]⟩
theorem grace_at_fifteen_days :
    let q := {shortIncomeArrear with demandForPortion := some ⟨2025,7,1⟩, paid := some ⟨2025,7,16⟩}
    (portionSegment q).map (·.through) = some ⟨2025,7,1⟩ ∧
    (portionSegment {q with kind := .penaltyOrAddition 19164}).isNone ∧
    (portionSegment {q with kind := .assessableAdditionalAmount}).isNone ∧
    (portionSegment {q with paid := some ⟨2025,7,17⟩,kind := .assessableAdditionalAmount}).map (·.origin) =
      some ⟨2025,7,1⟩ ∧
    (portionSegment {q with kind := .estimate19025}).isNone ∧
    (portionSegment {q with paid := some ⟨2025,7,17⟩,kind := .monthlyPart19132}).isNone :=
      by decide +kernel
def largeIncomeArrear : TaxPortion :=
  {shortIncomeArrear with
    part := 11, taxpayer := .cCorporation, taxUnderpaymentForPeriodCents := 10000001,
    noticesForRate := corporateExample.samePeriodNotices,
    chapter4DateBeforeAccelerationOrExtension := some ⟨2025,7,30⟩, paid := some ⟨2025,8,1⟩}
theorem accrual_crosses_rate_and_large_notice :
    dueInterestCents shortIncomeArrear = some 15 ∧
    dueInterestCents {shortIncomeArrear with
      otherStopsOnThisPortion := [⟨⟨2025,6,30⟩,some ⟨2025,6,30⟩⟩,⟨⟨2025,6,28⟩,some ⟨2025,6,30⟩⟩]} = some 7 ∧
    dueInterestCents largeIncomeArrear = some 16 ∧
    dueInterestCents {largeIncomeArrear with noticesForRate := (paidNoticeOn 31).samePeriodNotices} = none :=
    by decide +kernel
theorem deficiency_stop_reaches_balance :
    let q := {shortIncomeArrear with
      asOf := map12Suspension.asOf, item := some map12Suspension,
      chapter4DateBeforeAccelerationOrExtension := some ⟨2014,4,14⟩,paid := some ⟨2014,4,17⟩}
    dueInterestCents q = some 3 ∧
    dueInterestCents {q with item := none} = some 9 := by decide +kernel
end TaxLaw.StateProcedureLaw
