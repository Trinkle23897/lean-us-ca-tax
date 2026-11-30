import TaxLaw.RecoveryOfCharitablePensions
import TaxLaw.CertifiedBenefitRestrictions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan RetirementLaw California

structure FundingSegment where
  currentBP : Nat
  mean25BP : Nat
  deriving Repr, ToJson, FromJson

/-- Return hundredths of basis points before published-rate rounding. -/
def stabilized2025 (s : FundingSegment) :=
  let avg := max 500 s.mean25BP
  max (95*avg) (min (105*avg) (100*s.currentBP))

def publishedSegment (s : FundingSegment) := (stabilized2025 s + 50)/100

structure ValuationInputs where
  asOf : Date
  fmv : Nat
  averagedValue : Option Nat
  contributionsForPriorYearPV : Nat
  currentPaymentsBeforeAndInterest : Nat
  movedUnder420 : Nat
  firstSegment : FundingSegment
  secondSegment : FundingSegment
  thirdSegment : FundingSegment
  electYieldCurve : Bool
  lookbackMonths : Nat
  unfundedGroupVested : Nat
  changeInShortfall : Nat
  targetBeforeChange : Nat
  freshAssumptionsApproved : Bool
  amountsSchedulesReturnsAndElectionsReviewed : Bool
  deriving Repr, ToJson, FromJson

def valuedAssets (x : ValuationInputs) :=
  x.averagedValue.getD x.fmv + x.contributionsForPriorYearPV -
    x.currentPaymentsBeforeAndInterest - x.movedUnder420

def needsApproval430 (x : ValuationInputs) (covered : Bool) :=
  let d := x.changeInShortfall
  covered && x.unfundedGroupVested > 50000000 && (d > 50000000 || (d > 5000000 && 20*d ≥ x.targetBeforeChange))

structure RiskAndCost where
  ordinaryTarget : Nat
  ordinaryBenefitCost : Nat
  assetsPaidExpenses : Nat
  mandatoryEmployee : Nat
  addedAssumptionsTarget : Nat
  addedAssumptionsBenefitCost : Nat
  priorActualBP : Nat
  priorWithRiskBP : Nat
  priorGroupDailyPeak : Nat
  participants : Nat
  riskYearsPreviousFour : Nat
  consecutivePriorRisk : Nat
  newspaperElectionYear : Option Nat
  deriving Repr, ToJson, FromJson

def deficientAtRisk (x : RiskAndCost) :=
  x.priorGroupDailyPeak > 500 && x.newspaperElectionYear.isNone &&
    x.priorActualBP < 8000 && x.priorWithRiskBP < 7000

def loadingDue (x : RiskAndCost) :=
  deficientAtRisk x && x.riskYearsPreviousFour ≥ 2

def normalBeforeRisk (x : RiskAndCost) :=
  x.ordinaryBenefitCost + x.assetsPaidExpenses - x.mandatoryEmployee

def targetLoading25 (x : RiskAndCost) :=
  if loadingDue x then 25*(700*x.participants)+x.ordinaryTarget else 0

def normalLoading25 (x : RiskAndCost) :=
  if loadingDue x then x.ordinaryBenefitCost else 0

def fullRiskTargets25 (x : RiskAndCost) :=
  (25*x.addedAssumptionsTarget + targetLoading25 x,
    25*(x.addedAssumptionsBenefitCost + x.assetsPaidExpenses-x.mandatoryEmployee) + normalLoading25 x)

/-- Multiples of 1/25 preserve the 4% component until phasing is complete. -/
def adjustedRiskAmount (x : RiskAndCost) (base increased25 : Nat) :=
  let years := if deficientAtRisk x then min 5 (1+x.consecutivePriorRisk) else 0
  base + ((increased25 - 25*base)*years+124)/125

def annualRiskTarget (x : RiskAndCost) :=
  adjustedRiskAmount x x.ordinaryTarget (fullRiskTargets25 x).1

def annualRiskNormal (x : RiskAndCost) :=
  adjustedRiskAmount x (normalBeforeRisk x) (fullRiskTargets25 x).2

structure FundingOffsets where
  carry : Nat
  prefund : Nat
  surrender : Nat
  restrictedCarry : Bool
  restrictedPrefund : Bool
  priorFMVAdjusted : Nat
  priorPrefund : Nat
  priorNonRiskTarget : Nat
  applyAgainstDue : Nat
  deriving Repr, ToJson, FromJson

def balancesLeft (q : FundingOffsets) :=
  (q.carry - q.surrender,q.prefund-(q.surrender-q.carry))

def ratioForCredit (q : FundingOffsets) :=
  if q.priorNonRiskTarget == 0 then 10000 else
    10000*(q.priorFMVAdjusted-q.priorPrefund)/q.priorNonRiskTarget

structure CompanyPensionFunding where
  assets : ValuationInputs
  costs : RiskAndCost
  offsets : FundingOffsets
  survivingInstallmentsPV : Int
  olderShortfallCharge : Int
  newBaseActuarialCharge : Int
  waiverCharge : Nat
  waivedThisYear : Nat
  cashAtValuationDate : Nat
  removedBy436 : Nat
  payments : FundingPaymentYear
  deriving Repr, ToJson, FromJson

def netByBalances (q : CompanyPensionFunding) (shortfallTest : Bool) :=
  let p := q.offsets
  let b := balancesLeft p
  valuedAssets q.assets - (if shortfallTest && p.restrictedCarry then 0 else b.1) -
    (if shortfallTest && p.restrictedPrefund then 0 else b.2)

def companyFundingGap (x : CompanyPensionFunding) :=
  annualRiskTarget x.costs - netByBalances x true

def exemptionOnNewBase (x : CompanyPensionFunding) :=
  let b := balancesLeft x.offsets
  let reduce := if x.offsets.applyAgainstDue > b.1 then b.2 else 0
  decide (annualRiskTarget x.costs ≤ valuedAssets x.assets - reduce)

def nextFundingBase (x : CompanyPensionFunding) : Int :=
  if x.costs.newspaperElectionYear == some 2025 then Int.ofNat (companyFundingGap x)
  else if exemptionOnNewBase x || companyFundingGap x == 0 then 0
  else Int.ofNat (companyFundingGap x) - x.survivingInstallmentsPV

def schedule430 (q : CompanyPensionFunding) : CompanyPlan :=
  let cleared := companyFundingGap q == 0
  let old := if cleared || q.costs.newspaperElectionYear == some 2025 then 0 else q.olderShortfallCharge
  let newCharge := if nextFundingBase q == 0 then 0 else q.newBaseActuarialCharge
  ⟨netByBalances q false,annualRiskTarget q.costs,annualRiskNormal q.costs,(old+newCharge).toNat,
    if cleared then 0 else q.waiverCharge,q.offsets.applyAgainstDue,q.cashAtValuationDate,0⟩

def validatedMinimum430 (x : CompanyPensionFunding) : Option (Nat × Nat) := do
  let c := x.costs
  let v := x.assets
  let y := x.payments.firstMonth
  guard (v.amountsSchedulesReturnsAndElectionsReviewed && y.valid2025 && v.asOf.valid &&
    y.stamp ≤ v.asOf.stamp && v.asOf.stamp < (ISO.afterMonths y 12).stamp &&
    (v.asOf.stamp == y.stamp || c.priorGroupDailyPeak ≤ 100) && v.lookbackMonths ≤ 4 &&
    (!needsApproval430 v x.payments.coveredBy4021 || v.freshAssumptionsApproved) &&
    v.averagedValue.all (fun n => 9*v.fmv ≤ 10*n && 10*n ≤ 11*v.fmv))
  guard (c.riskYearsPreviousFour ≤ 4 && min c.consecutivePriorRisk 4 ≤ c.riskYearsPreviousFour &&
    c.newspaperElectionYear.all (fun n => n ≤ 2025))
  let p := x.offsets
  let b := balancesLeft p
  let n := EmployeePlan.minimumRequired (schedule430 x)
  guard (p.surrender ≤ p.carry+p.prefund && x.waivedThisYear ≤ n &&
    (!p.restrictedCarry || b.1 == 0 || p.applyAgainstDue == 0) &&
    (!p.restrictedPrefund || p.applyAgainstDue ≤ b.1))
  let minAfter := n-x.waivedThisYear
  let remaining ← balances430 ⟨minAfter,ratioForCredit p,b.1,b.2,p.applyAgainstDue⟩
  return (minAfter,remaining.1-x.cashAtValuationDate)

def pressYear (x : CompanyPensionFunding) := x.costs.newspaperElectionYear.isSome
end TaxLaw.CorporateEarningsLaw
