import TaxLaw.PlanConflict

namespace TaxLaw.EmployeePlan
open Lean SourceReading

-- §430 ordinary single-employer defined benefit plan. Amounts at
-- valuation date after §430(f),(j) elections/adjustments as indicated.
structure CompanyPlan where
  assetsNetOfRequiredBalances : Nat
  target : Nat
  normalCost : Nat
  shortfallInstallment : Nat
  waiverInstallment : Nat
  eligibleOffsetElected : Nat
  actualAtValuationDate : Nat
  olderStillUnpaid : Nat
  deriving Repr, ToJson, FromJson
def minimumRequired (x : CompanyPlan) :=
  if x.assetsNetOfRequiredBalances < x.target then x.normalCost+x.shortfallInstallment+x.waiverInstallment
  else x.normalCost-(x.assetsNetOfRequiredBalances-x.target)
def unpaid (x : CompanyPlan) := minimumRequired x-x.eligibleOffsetElected-x.actualAtValuationDate
def singleFunding : Article "US:430" :=
  ⟨direct (fun _ => true) minimumRequired⟩
theorem covered_target (x : CompanyPlan) (h : x.assetsNetOfRequiredBalances ≥ x.target+x.normalCost) :
    minimumRequired x = 0 ∧ unpaid x = 0 := by unfold unpaid minimumRequired; split <;> omega

-- Include all statutory charges/credits and adjustments from inception.
structure Book where
  charges : Nat
  credits : Nat
  fundingBP : Nat
  deriving Repr, ToJson, FromJson
def deficit (b : Book) := b.charges-b.credits
def restoration (b : Book) := decide (b.fundingBP < 8000)
def multiFunding : Article "US:431" := ⟨direct (fun _ => true) deficit⟩
def csecFunding : Article "US:433" :=
  ⟨direct (fun _ => true) (fun z => (deficit z,restoration z))⟩
inductive FundType where
  | company (terms : CompanyPlan) | purchase (required made : Nat) | multi (b : Book) | csec (b : Book)
  deriving Repr, ToJson, FromJson
def currentShortfall : FundType → Nat
  | .company p => unpaid p
  | .purchase target made => target-made
  | .multi b | .csec b => deficit b
def fundedByRule : Article "US:412" :=
  ⟨direct (fun _ => true) (fun t => currentShortfall t == 0)⟩

-- §436(d) accelerated distributions and (e) benefit accruals.
structure Protection where
  adjustedFundingBP : Nat
  bankrupt : Bool
  specialCertification100 : Bool
  continuouslyFrozenSince20050901 : Bool
  unrestrictedPaymentCents : Nat
  guaranteePVCents : Nat
  priorPaymentRestrictedPeriod : Bool
  contributionRestoresAccrual : Bool
  deriving Repr, ToJson, FromJson
def payable (p : Protection) :=
  if p.continuouslyFrozenSince20050901 then p.unrestrictedPaymentCents
  else if p.adjustedFundingBP < 6000 || (p.bankrupt && !p.specialCertification100) then 0
  else if p.adjustedFundingBP < 8000 then
    if p.priorPaymentRestrictedPeriod then 0
    else min (p.unrestrictedPaymentCents/2) p.guaranteePVCents
  else p.unrestrictedPaymentCents
def accrualBlocked (p : Protection) :=
  p.adjustedFundingBP < 6000 && !p.contributionRestoresAccrual
def reducedFunding : Article "US:436" := ⟨direct (fun _ => true) (fun p => (payable p,accrualBlocked p))⟩

theorem two_limits (p : Protection)
    (live : !p.continuouslyFrozenSince20050901) (low : p.adjustedFundingBP < 8000) :
    payable p ≤ p.guaranteePVCents ∧ 2*payable p ≤ p.unrestrictedPaymentCents := by
  simp only [payable]; grind

def suspend (total basic resource : Nat) := total-max basic resource
def insolvent : Article "US:418E" :=
  ⟨direct (fun q : Bool × Bool × Nat × Nat × Nat => q.1 && !q.2.1)
    (fun q => suspend q.2.2.1 q.2.2.2.1 q.2.2.2.2)⟩
theorem keep_basic (total basic available : Nat) (h : basic ≤ total) :
    total-suspend total basic available ≥ basic ∧
    total-suspend total basic available = min total (max basic available) := by unfold suspend; omega
end TaxLaw.EmployeePlan
