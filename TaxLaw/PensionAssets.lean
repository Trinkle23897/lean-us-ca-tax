import TaxLaw.BenefitFund

namespace TaxLaw.EmployeePlan
open Lean SourceReading

-- §420 ordinary current-year health/life transfers. Reduce both valuations
-- for §430(f) balances before input. Use the lower valuation.
structure FundingYear where
  netMarket : Nat
  netStatutory : Nat
  targetAndNormalCost : Nat
  deriving Repr, ToJson, FromJson
def value (y : FundingYear) := min y.netMarket y.netStatutory
def wellFunded (y : FundingYear) := decide (10*value y > 11*y.targetAndNormalCost)

structure Redirect where
  thisYear : FundingYear
  previous : FundingYear × FundingYear
  requested : Nat
  reasonableRetireeEstimate : Nat
  onlyTransferToPlanAccountLawfulVestedUseRules : Bool
  applicableEmployerCostPrior : Nat × Nat
  highestOverlappingRequired : Nat
  guaranteedAnnualCost : Nat
  yearsGuaranteed : Nat
  attributableIncome : Nat
  usedForEligibleLiabilities : Nat
  usual420NoFutureTransfersOrSpecialRules : Bool
  deriving Repr, ToJson, FromJson
def limitedTransfer (x : Redirect) :=
  400*x.requested ≤ 7*value x.thisYear && wellFunded x.previous.1 && wellFunded x.previous.2
def ceilingTransfer (x : Redirect) :=
  let y := x.thisYear
  let m := Retirement.centsUp (y.targetAndNormalCost * (if limitedTransfer x then 110 else 125)) 100
  let excess := min (value y - m) x.reasonableRetireeEstimate
  if limitedTransfer x then min excess (7*value y/400) else excess
def maintainedFor (x : Redirect) := if limitedTransfer x then 7 else 5
def costFloor (x : Redirect) :=
  max x.highestOverlappingRequired (max x.applicableEmployerCostPrior.1 x.applicableEmployerCostPrior.2)
def canRedirect (x : Redirect) :=
  x.requested > 0 && x.requested ≤ ceilingTransfer x &&
    x.onlyTransferToPlanAccountLawfulVestedUseRules &&
    maintainedFor x ≤ x.yearsGuaranteed && costFloor x ≤ x.guaranteedAnnualCost
def repayToPlan (x : Redirect) := x.requested+x.attributableIncome-x.usedForEligibleLiabilities
def healthTransfer : Article "US:420" :=
  ⟨direct (fun x => x.usual420NoFutureTransfersOrSpecialRules && canRedirect x)
    (fun x => (repayToPlan x,20*repayToPlan x))⟩

-- §4980(d)(2). A replacement transfer must precede the reversion.
-- Inputs exclude the §4980(c)(2)(B) exceptions. Use the original
-- *maximum* reversion for the transfer and benefit-increase tests.
structure Termination where
  maximumRevertible : Nat
  netReversion : Nat
  employedActive : Nat
  alsoActiveInReplacement : Nat
  directReplacementBeforeReversion : Nat
  timelyAmendmentBenefitPV : Nat
  proRataQualifiedBenefitPV : Nat
  replacementOtherwiseQualified : Bool
  proRataBenefitsOtherwiseQualified : Bool
  bankruptcyLiquidation : Bool
  deriving Repr, ToJson, FromJson
def replacement (t : Termination) :=
  t.replacementOtherwiseQualified && 100*t.alsoActiveInReplacement ≥ 95*t.employedActive &&
    -- Rev. Rul. 2003-85: an eligible larger direct transfer also qualifies.
    4*t.directReplacementBeforeReversion ≥ t.maximumRevertible-4*t.timelyAmendmentBenefitPV
def lower (t : Termination) :=
  t.bankruptcyLiquidation || replacement t ||
    (t.proRataBenefitsOtherwiseQualified && 5*t.proRataQualifiedBenefitPV ≥ t.maximumRevertible)
def terminationTaxCents (t : Termination) := t.netReversion*(if lower t then 20 else 50)
def reversion : Article "US:4980" :=
  ⟨checked (fun _ => true) lower (fun t => t.netReversion*50) (fun t => t.netReversion*20)
    terminationTaxCents (by intro t _; unfold terminationTaxCents; split <;> rfl)⟩
theorem reversion_rates (t : Termination) :
    (replacement t → terminationTaxCents t = 20*t.netReversion) ∧
    (lower t = false → terminationTaxCents t = 50*t.netReversion) := by
  simp [terminationTaxCents,lower,Nat.mul_comm]; grind
theorem additional_years (x : Redirect) (small : limitedTransfer x) (h : x.yearsGuaranteed < 7) :
    canRedirect x = false := by simp [canRedirect,maintainedFor,small]; omega

structure Outflow where
  lowerAssetTest : Bool
  thresholdForRequestedAmount : Nat
  maintenanceYears : Nat
  costProtected : Nat
  qualifies : Bool
  mustRetransfer : Option Nat
  employerExciseCents : Option Nat
  deriving DecidableEq, Repr, ToJson
def releaseFunds (x : Redirect) : Except String Outflow := do
  if !x.usual420NoFutureTransfersOrSpecialRules ||
    x.usedForEligibleLiabilities > x.requested+x.attributableIncome then
    throw "Use current-year retiree liabilities, one aggregate transfer, established actuarial and per-retiree costs, ordinary plan and vesting."
  let ok := canRedirect x
  return ⟨limitedTransfer x,ceilingTransfer x,maintainedFor x,costFloor x,ok,
    if ok then some (repayToPlan x) else none,if ok then some (20*repayToPlan x) else none⟩
def protectBenefits (extra : Nat) : Redirect :=
  let y := FundingYear.mk 1300000 1200000 1000000
  ⟨y,(y,y),21000+extra,30000,true,(1400,1600),0,1600,7,500,19000,true⟩
end TaxLaw.EmployeePlan
