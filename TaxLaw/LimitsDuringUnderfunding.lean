import TaxLaw.InstallmentsAndLiquidity
namespace TaxLaw.RetirementLaw
open Lean

/-- §436(b),(c),(e),(g). The AFTAP values (basis points) and
    sufficient extra contributions are actuarial inputs including
    the effects of §§436(f),(h),(i). The first five years count
    predecessor plans. The start-up exception does not cover (d). -/
structure ChangeInObligation where
  withinFirstFive : Bool
  aftapBeforeBP : Nat
  aftapAfterBP : Nat
  targetIncrease : Nat
  contributionToReachThreshold : Nat
  extraPaid : Nat
  newOrIncreasedLiability : Bool
  nonCompensationFormulaWithinAverageWageGrowth : Bool
  coveredUnpredictableEventOccurred : Bool
  deriving Repr, ToJson, FromJson

def needed436 (amendment : Bool) (q : ChangeInObligation) :=
  let limit := if amendment then 8000 else 6000
  if q.withinFirstFive ||
     (if amendment then !q.newOrIncreasedLiability || q.nonCompensationFormulaWithinAverageWageGrowth
                    else !q.coveredUnpredictableEventOccurred) then 0
  else if q.aftapBeforeBP < limit then q.targetIncrease
  else if q.aftapAfterBP < limit then q.contributionToReachThreshold
  else 0

def releaseContribution (amendment : Bool) (q : ChangeInObligation) :=
  needed436 amendment q-q.extraPaid

def NeededWithChange (amendment : Bool) (q : ChangeInObligation) (n : Nat) :=
  let level := if amendment then 8000 else 6000
  let subject := ¬q.withinFirstFive ∧ (if amendment then
        q.newOrIncreasedLiability ∧ ¬q.nonCompensationFormulaWithinAverageWageGrowth
      else q.coveredUnpredictableEventOccurred=true)
  (¬subject → n=0) ∧
  (subject → q.aftapBeforeBP<level → n+min q.extraPaid q.targetIncrease=q.targetIncrease) ∧
  (subject → q.aftapBeforeBP≥level → q.aftapAfterBP<level →
       n+min q.extraPaid q.contributionToReachThreshold=q.contributionToReachThreshold) ∧
  (level ≤ min q.aftapAfterBP q.aftapBeforeBP → n=0)

theorem initially_below_or_crossing (amendment : Bool) (q : ChangeInObligation) (v : Nat) :
    some (releaseContribution amendment q)=some v ↔ NeededWithChange amendment q v := by
  cases amendment <;> simp [releaseContribution,needed436,NeededWithChange] <;> grind

structure RequestedPayment where
  singlePlan : EmployeePlan.Protection
  firstFiveWithPredecessors : Bool
  withinProhibitedDefinition : Bool
  immediateWithoutConsent411 : Bool
  deriving Repr, ToJson, FromJson

def underPaymentLimits (x : RequestedPayment) :=
  ((if x.withinProhibitedDefinition && !x.immediateWithoutConsent411
   then EmployeePlan.payable x.singlePlan else x.singlePlan.unrestrictedPaymentCents),
   !x.firstFiveWithPredecessors && EmployeePlan.accrualBlocked x.singlePlan)

def StandardPayment (q : EmployeePlan.Protection) (v : Nat) :=
  if q.bankrupt ∧ ¬q.specialCertification100 then v=0
  else if q.adjustedFundingBP ≥ 8000 then v=q.unrestrictedPaymentCents
  else if q.adjustedFundingBP < 6000 ∨ q.priorPaymentRestrictedPeriod then v=0
  else v≤q.guaranteePVCents ∧ 2*v ≤ q.unrestrictedPaymentCents ∧
    (v=q.guaranteePVCents ∨ q.unrestrictedPaymentCents < 2*(v+1))

def AcceleratedAndAccrual (x : RequestedPayment) (v : Nat × Bool) :=
  let p := x.singlePlan
  (v.2 ↔ ¬x.firstFiveWithPredecessors ∧ p.adjustedFundingBP < 6000 ∧ ¬p.contributionRestoresAccrual) ∧
  if ¬x.withinProhibitedDefinition ∨ x.immediateWithoutConsent411 ∨ p.continuouslyFrozenSince20050901
  then v.1=p.unrestrictedPaymentCents else StandardPayment p v.1

theorem payment_and_accrual_differ (x : RequestedPayment) (v : Nat × Bool) :
    some (underPaymentLimits x)=some v ↔ AcceleratedAndAccrual x v := by
  have h (q : EmployeePlan.Protection) (n : Nat) : EmployeePlan.payable q = n ↔
      if q.continuouslyFrozenSince20050901 then n=q.unrestrictedPaymentCents else StandardPayment q n := by
    simp [EmployeePlan.payable,StandardPayment];grind
  have amount := h x.singlePlan v.1
  cases v
  simp [underPaymentLimits,AcceleratedAndAccrual,EmployeePlan.accrualBlocked]
  grind

def paymentAt (bp : Nat) : RequestedPayment :=
  ⟨⟨bp,false,false,false,40000000,17600000,false,false⟩,true,true,false⟩
def pensionIncrease (afterBP : Nat) : ChangeInObligation :=
  ⟨false,8500,afterBP,10000,850,325,true,false,true⟩
end TaxLaw.RetirementLaw
