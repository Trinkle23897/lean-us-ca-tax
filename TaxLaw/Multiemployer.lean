import TaxLaw.PlanFunding

namespace TaxLaw.EmployeePlan
open Lean SourceReading

-- §432(b). Dollar projections and first deficiency years are separate
-- on the two statutory amortization assumptions. Offset 0 is this year.
structure Outlook where
  fundedBP : Nat
  shortAssetsAndContributionsSevenYearsNonforfeitable : Bool
  shortAssetsAndContributionsFiveYearsAll : Bool
  firstDeficiencyIgnoringExtensions : Option Nat
  firstDeficiencyWithExtensions : Option Nat
  costAndUnfundedInterestExceedContributions : Bool
  inactiveBenefitPVHigher : Bool
  timelyElectionProjectedCriticalFive : Bool
  previouslyNotAtRiskAndNormalProjectedYearTen : Bool
  inactiveCountExceedsTwiceActive : Bool
  firstExpectedInsolvency : Option Nat
  deriving Repr, ToJson, FromJson

def critical (p : Outlook) :=
  (p.fundedBP < 6500 && p.shortAssetsAndContributionsSevenYearsNonforfeitable) ||
  p.firstDeficiencyIgnoringExtensions.any (fun n => n ≤ (if p.fundedBP ≤ 6500 then 4 else 3)) ||
  (p.costAndUnfundedInterestExceedContributions && p.inactiveBenefitPVHigher &&
    p.firstDeficiencyIgnoringExtensions.any (· ≤ 4)) || p.shortAssetsAndContributionsFiveYearsAll
inductive Condition where
  | normal | endangered | serious | criticalPlan | declining
  deriving Repr, ToJson, DecidableEq

def evaluate (p : Outlook) : Condition :=
  let low := p.fundedBP < 8000
  let deficient := p.firstDeficiencyWithExtensions.any (· ≤ 6)
  if critical p then
    let span := if p.inactiveCountExceedsTwiceActive || low then 19 else 14
    if p.firstExpectedInsolvency.any (· ≤ span) then .declining else .criticalPlan
  else if p.timelyElectionProjectedCriticalFive then .criticalPlan
  else if p.previouslyNotAtRiskAndNormalProjectedYearTen then .normal
  else if low && deficient then .serious
  else if low || deficient then .endangered
  else .normal
def rehab (c : Condition) := c == .criticalPlan || c == .declining
def surcharge (c : Condition) (initial : Bool) (subjectAfterNoticeUntilNewSchedule : Nat) :=
  if rehab c then (if initial then 5 else 10)*subjectAfterNoticeUntilNewSchedule else 0
def endangered : Article "US:432" := ⟨direct (fun _ => true) evaluate⟩
theorem declining_must_be_critical (p : Outlook) (h : evaluate p = .declining) :
    critical p ∧ p.firstExpectedInsolvency.any (· ≤ 19) := by
  simp only [evaluate] at h
  cases hi : p.firstExpectedInsolvency <;> simp only [hi,Option.any] at * <;> grind

structure Financials where
  kind : FundType
  beginningYearOutlook : Option Outlook
  singleEmployerRestrictions : Option Protection
  initialCritical : Bool := false
  coveredContributionsAfterNotice : Nat := 0
  unpaidImprovementOrRehabContributions : Nat := 0
  requiredBenchmarkIfFailed : Option Nat := none
  sponsorDaysLate : Nat := 0
  uncorrectedAtClosedTaxPeriod : Nat := 0
  valuationAdjustmentsStatusDeadlineAndNoOtherReliefConfirmed : Bool
  deriving Repr, ToJson, FromJson
structure Assessment where
  multiStatus : Option Condition
  needsCSECRestoration : Bool
  generalRequirementBeforeOffsets : Option Nat
  minimumRemaining : Nat
  chargeBase : Nat
  additionalPaymentToPlanCents : Nat
  firstExciseCents : Nat
  secondExciseCents : Nat
  lateContributionTaxCents : Nat
  sponsorLateTaxCents : Nat
  maximumAcceleratedCents : Option Nat
  accrualCeases : Option Bool
  deriving DecidableEq, Repr, ToJson

def taxes (x : Financials) : Assessment :=
  let s := x.beginningYearOutlook.map evaluate
  let c := s.getD .normal
  let n := currentShortfall x.kind
  let late := x.sponsorDaysLate
  let full := match x.kind with
    | .company y => n+y.olderStillUnpaid
    | _ => n
  let rest := match x.kind with | .csec b => restoration b | _ => false
  let legalBase :=
    if let some needed := x.requiredBenchmarkIfFailed then max n needed
    else if rehab c then 0 else full
  let adoption := if late == 0 then 0 else
    if rest then 10000*late
    else if rehab c then max (5*n) (110000*late) else 0
  let ordinary := match x.kind with | .company y => some (minimumRequired y) | _ => none
  ⟨s,rest,ordinary,n,legalBase,surcharge c x.initialCritical x.coveredContributionsAfterNotice,
   legalBase * (if s.isSome then 5 else 10),100*min legalBase x.uncorrectedAtClosedTaxPeriod,
   100*x.unpaidImprovementOrRehabContributions,adoption,
   x.singleEmployerRestrictions.map payable,x.singleEmployerRestrictions.map accrualBlocked⟩
def fundingExcise : Article "US:4971" :=
  ⟨direct (fun x => x.valuationAdjustmentsStatusDeadlineAndNoOtherReliefConfirmed) taxes⟩
theorem critical_not_double (x : Financials) (p : Outlook)
    (got : x.beginningYearOutlook = some p) (bad : rehab (evaluate p))
    (current : x.requiredBenchmarkIfFailed = none) :
    (taxes x).firstExciseCents = 0 ∧
    (taxes x).lateContributionTaxCents = 100*x.unpaidImprovementOrRehabContributions := by
  simp [taxes,got,current,bad]

def fundReview (x : Financials) : Except String Assessment := do
  let valid :=
    match x.kind with
    | .company _ => x.beginningYearOutlook.isNone && x.singleEmployerRestrictions.isSome
    | .multi _ => x.beginningYearOutlook.isSome && x.singleEmployerRestrictions.isNone
    | .csec _ => x.beginningYearOutlook.isNone && x.singleEmployerRestrictions.isNone
    | .purchase .. => false
  let r := taxes x
  let c := r.multiStatus.getD .normal
  if !x.valuationAdjustmentsStatusDeadlineAndNoOtherReliefConfirmed || !valid ||
      (x.requiredBenchmarkIfFailed.isSome && !(rehab c) && c != .serious) ||
      (x.sponsorDaysLate > 0 && !(rehab c || r.needsCSECRestoration)) ||
      (x.unpaidImprovementOrRehabContributions > 0 && c == .normal) ||
      x.sponsorDaysLate > 365 || x.uncorrectedAtClosedTaxPeriod > r.chargeBase then
    throw "Verify actuarial inputs, §432 applicability and status, correction period, required schedules, post-notice amounts and sponsor failures. Exclude liquidity shortfalls, special assistance, earlier-status overrides, waivers and §436 exceptions."
  return r

def shortCompany (bp : Nat) : Financials :=
  let t : CompanyPlan := ⟨bp*100,1000000,40000,13000,0,0,20000,0⟩
  let p := Protection.mk bp false false false 40000000 17600000 false false
  {kind := .company t,beginningYearOutlook := none,singleEmployerRestrictions := some p,
   valuationAdjustmentsStatusDeadlineAndNoOtherReliefConfirmed := true}
def unionPlan (bp : Nat) (extra := 0) : Financials :=
  let p := Outlook.mk bp false false (some 4) (some 5) false false false false false (some 18)
  {kind := .multi ⟨100000,100000,bp⟩,beginningYearOutlook := some p,singleEmployerRestrictions := none,
   initialCritical := true,coveredContributionsAfterNotice := 30000,unpaidImprovementOrRehabContributions := 2000,
   requiredBenchmarkIfFailed := if extra == 0 then none else some extra,
   valuationAdjustmentsStatusDeadlineAndNoOtherReliefConfirmed := true}
def cooperative : Financials :=
  {kind := .csec ⟨100000,90000,7700⟩,beginningYearOutlook := none,singleEmployerRestrictions := none,
   sponsorDaysLate := 5,uncorrectedAtClosedTaxPeriod := 2500,
   valuationAdjustmentsStatusDeadlineAndNoOtherReliefConfirmed := true}
end TaxLaw.EmployeePlan
