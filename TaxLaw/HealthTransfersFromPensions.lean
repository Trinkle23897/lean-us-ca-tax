import TaxLaw.CompanyBusinessTests
import TaxLaw.PensionToRetireeBenefits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan California

inductive LiabilityPeriod where
  | annual | future | bargained
  deriving ToJson, FromJson, Repr, DecidableEq

structure CareLiability where
  cashDirectAndAdministrationExcludingKey : Nat
  covered : Nat
  segregatedAssetsBeforeTransfer : Nat
  presentValue : Nat
  deriving ToJson, FromJson, Repr

def targetLiability (p : LiabilityPeriod) (q : CareLiability) : Option Nat :=
  if p == .bargained then some (q.presentValue-q.segregatedAssetsBeforeTransfer)
  else if q.cashDirectAndAdministrationExcludingKey == 0 then some 0
  else if q.presentValue == 0 || q.covered == 0 then none
  else some (q.cashDirectAndAdministrationExcludingKey*
    (q.presentValue-q.segregatedAssetsBeforeTransfer)/q.presentValue)

structure LongFundingTerms where
  firstYear : Nat
  lastYear : Nat
  laterReasonableLiabilities : List Nat
  meetsPre1999MaintenanceElection : Bool
  minimumCostsEstablished : Nat
  agreementCoversTransferAndWrittenNoticeDelivered : Bool
  retireeCosts2005OfEmployerOrPredecessor : Nat
  grossReceipts2005 : Nat
  requiredBargainedAnnualAveragePerCovered : Nat
  qualifiedFutureRetireesIncludedByAgreement : Bool
  priorYearEmployerGross : Nat
  priorYearQualifiedRetireeHealthLiabilities : Nat
  permittedCoverageReductionTakenAsCostReduction : Nat
  maintenanceValuation : FundingYear
  terminationElectionByEnd2021 : Option Date
  effectiveCalendarYear : Nat
  deficitAtFinalOriginalValuation : Bool
  previouslyReached120InFourYears : Bool
  equivalentTransferredBackByFifthYear : Bool
  deriving ToJson, FromJson, Repr

structure PensionAssetsMoved where
  route : LiabilityPeriod
  facts : Redirect
  health : CareLiability
  life : CareLiability
  period : LongFundingTerms
  earlierTransfersSameLiabilities : Nat
  directOtherLiabilitiesPaid : Nat
  multiemployerModifiedTestsEstablished : Option Bool
  transferOn : Date
  dutiesThroughPeriodAndValuationsVerified : Bool
  deriving ToJson, FromJson, Repr

def PensionAssetsMoved.transferYear (z : PensionAssetsMoved) := z.transferOn.year

def qualifiedCareBudget (z : PensionAssetsMoved) : Option Nat := do
  let x := z.period
  let h ← targetLiability z.route z.health
  let l ← targetLiability z.route z.life
  let basic := h+l-z.earlierTransfersSameLiabilities
  match z.route with
  | .annual | .bargained => return min basic z.facts.reasonableRetireeEstimate
  | .future =>
    guard (z.transferYear ≤ x.firstYear && x.firstYear < x.lastYear && x.lastYear < z.transferYear+10)
    let firstIncluded := x.firstYear == z.transferYear
    guard (x.laterReasonableLiabilities.length == x.lastYear-x.firstYear+(if firstIncluded then 0 else 1))
    return (if firstIncluded then min basic z.facts.reasonableRetireeEstimate else 0)+x.laterReasonableLiabilities.sum

def originalCareProvider (x : LongFundingTerms) :=
  x.grossReceipts2005 > 0 && 20*x.retireeCosts2005OfEmployerOrPredecessor ≥ x.grossReceipts2005

def lowerCostInstead (x : LongFundingTerms) :=
  x.priorYearEmployerGross > 0 && 20*x.priorYearQualifiedRetireeHealthLiabilities ≥ x.priorYearEmployerGross

def smallerAssetTransfer (x : PensionAssetsMoved) :=
  x.transferOn.stamp > 20221229 && x.route != .bargained && limitedTransfer x.facts

def maintenanceHorizon (x : PensionAssetsMoved) :=
  let usual := if smallerAssetTransfer x then maintainedFor x.facts else 5
  match x.route with
  | .annual => usual
  | .future => x.period.lastYear-x.period.firstYear+usual
  | .bargained => x.period.lastYear+1-x.period.firstYear

def fundingThreshold (x : PensionAssetsMoved) :=
  if smallerAssetTransfer x then 110 else if x.route == .annual then 125 else 120

def currentFundingCeiling (x : PensionAssetsMoved) : Option Nat := do
  let allowed ← qualifiedCareBudget x
  let y := x.facts.thisYear
  let floor := Retirement.centsUp (fundingThreshold x*y.targetAndNormalCost) 100
  return min allowed (value y-floor)

def costsGuaranteed (q : PensionAssetsMoved) : Bool :=
  let t := q.period
  let x := q.facts
  let unionFloor := originalCareProvider t && t.agreementCoversTransferAndWrittenNoticeDelivered &&
    t.minimumCostsEstablished ≥ t.requiredBargainedAnnualAveragePerCovered
  let reduction := if lowerCostInstead t then t.permittedCoverageReductionTakenAsCostReduction else 0
  x.yearsGuaranteed ≥ maintenanceHorizon q &&
    match q.route with
    | .annual => unionFloor || x.guaranteedAnnualCost+reduction ≥ costFloor x
    | .future => t.meetsPre1999MaintenanceElection || t.minimumCostsEstablished+reduction ≥ costFloor x
    | .bargained => unionFloor && t.firstYear == q.transferYear && t.lastYear ≥ t.firstYear

def earlyAssetReturn (q : PensionAssetsMoved) :=
  q.route == .future && q.period.terminationElectionByEnd2021.any (fun d =>
    d.valid && q.transferOn.stamp ≤ d.stamp && d.year ≤ 2021 && d.year < q.period.effectiveCalendarYear &&
      q.period.effectiveCalendarYear ≤ q.period.lastYear)

def maintenanceRate2025 (q : PensionAssetsMoved) : Option Nat :=
  let t := q.period
  let gap := 2025-t.lastYear
  let recovered := t.previouslyReached120InFourYears || (gap < 5 &&
    5*value t.maintenanceValuation ≥ 6*t.maintenanceValuation.targetAndNormalCost)
  if q.route == .annual || t.firstYear > 2025 then none
  else if !earlyAssetReturn q then
    if 2025 ≤ t.lastYear then some (fundingThreshold q) else none
  else if gap == 0 then some 100
  else if gap ≤ 5 && t.deficitAtFinalOriginalValuation && !recovered then some (100+4*gap)
  else none

def capitalRestoration (q : PensionAssetsMoved) : Option Nat :=
  let y := q.period.maintenanceValuation
  (maintenanceRate2025 q).map (fun n => Retirement.centsUp (n*y.targetAndNormalCost) 100-value y)

def compliantCareTransfer (q : PensionAssetsMoved) : Bool :=
  let z := q.facts
  q.dutiesThroughPeriodAndValuationsVerified && q.transferOn.valid && q.transferYear ≤ 2032 &&
    q.multiemployerModifiedTestsEstablished.all (fun yes => yes && q.route == .annual) &&
    z.onlyTransferToPlanAccountLawfulVestedUseRules && z.usedForEligibleLiabilities ≤ z.requested+z.attributableIncome &&
    z.requested > 0 && (currentFundingCeiling q).any (z.requested ≤ ·) && costsGuaranteed q

def unreimbursedAssets (q : PensionAssetsMoved) : Option Nat :=
  let yearEnd := if q.route == .annual then q.transferYear
    else if earlyAssetReturn q then q.period.effectiveCalendarYear else q.period.lastYear
  if compliantCareTransfer q && yearEnd == 2025 then some (repayToPlan q.facts) else none
end TaxLaw.CorporateEarningsLaw
