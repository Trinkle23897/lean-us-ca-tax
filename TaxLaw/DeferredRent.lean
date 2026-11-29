import TaxLaw.DamageAwards

namespace TaxLaw.Accounts
open SourceReading Lean

/-- Classify after §1.467-1 regulatory exceptions. Present-value and
    interest amounts are established separately for each period. -/
structure Rental where
  tangibleLease : Bool
  delayedPastFollowingYear : Bool
  regulatedIncreasesDecreasesOrPrepayment : Bool
  groupedExpectedRentAndOtherValue : Nat
  leasebackWithinTwoYears : Bool
  term : Nat
  recovery : Nat
  avoidanceAndDisqualificationFound : Bool
  periodAllocationRecognized : Bool
  afrAtSigningBP : Nat
  allocatedOrProportionalRent : Nat
  constantThisYear : Nat
  interestOnOutstanding : Int
  disposalUpperAfterOrdinary : Nat
  priorUnderstatement : Nat

def regulated (q : Rental) := q.tangibleLease && q.groupedExpectedRentAndOtherValue > 250000 &&
  (q.delayedPastFollowingYear || q.regulatedIncreasesDecreasesOrPrepayment)

def accrued (x : Rental) :=
  let long := x.leasebackWithinTwoYears || 4*x.term > 3*x.recovery
  let constant := !x.periodAllocationRecognized || (long && x.avoidanceAndDisqualificationFound)
  let ordinary := if long && !constant then min x.disposalUpperAfterOrdinary x.priorUnderstatement else 0
  -- Effective interest rate in tenths of a basis point, semiannual.
  (11*x.afrAtSigningBP,constant,x.interestOnOutstanding +
    (if constant then x.constantThisYear else x.allocatedOrProportionalRent : Nat),ordinary)

def leasing : Article "US:467" := ⟨direct regulated accrued⟩

theorem not_twice (q : Rental) (h : (accrued q).2.1) :
    (accrued q).2.2.2 = 0 := by simp only [accrued] at *; simp [h]

structure Lease where
  durationMonths : Nat
  classLifeMonths : Nat
  aircraftFixedWingOrVessel : Bool
  fixedOrBelowOrAboveMarketOption : Option Nat
  basis : Nat
  supportAuthorizedBP : Nat
  supportMaximumEver : Nat
  atExercise : Nat
  zeroAllowanceFunds : Nat
  maintainedEquity : Nat
  residualAfterRiskShift : Nat
  lesseeTakesLossOn25Decline : Bool
  lesseeLossAtZeroBP : Nat
  additionalRegulatoryDisqualifier : Bool
  deriving Repr, ToJson, FromJson

def leaseTests (x : Lease) :=
  let security := x.zeroAllowanceFunds == 0 &&
    10000*x.supportMaximumEver ≤ x.basis*x.supportAuthorizedBP &&
    !x.fixedOrBelowOrAboveMarketOption.any (fun n => 2*x.atExercise > n)
  let equity := x.durationMonths ≤ 60 ||
      (5*x.maintainedEquity ≥ x.basis && 5*x.residualAfterRiskShift ≥ x.basis)
  let risk := x.durationMonths ≤ 60 ||
      (!x.lesseeTakesLossOn25Decline && x.lesseeLossAtZeroBP ≤ 5000 && !x.additionalRegulatoryDisqualifier)
  let option := x.fixedOrBelowOrAboveMarketOption.isNone || x.classLifeMonths ≤ 84 || x.aircraftFixedWingOrVessel
  (security,equity,risk,option)

inductive Use where | currentlyExempt | former | noUse
  deriving DecidableEq, Repr, FromJson, ToJson
structure Opportunity where
  usage : Use
  tenancy : Lease
  allocableIncome : Nat
  expenseIncludingAllocatedInterest : Nat
  carriedLoss : Nat
  entireRecognizedUnrelatedSale : Bool
  confirmedStatutoryScopeAndAllLeaseDates : Bool
  deriving Repr, ToJson, FromJson

structure BeforePassive where
  supportOK : Bool
  equityOK : Bool
  riskOK : Bool
  optionOK : Bool
  leaseExcepted : Bool
  expenseThrough470 : Nat
  held : Nat
  deriving DecidableEq, Repr, ToJson

def loss (x : Opportunity) :=
  let (s,e,r,p) := leaseTests x.tenancy
  let exception := x.usage == Use.currentlyExempt && s && e && r && p
  let gross := x.expenseIncludingAllocatedInterest+x.carriedLoss
  let limited := if x.entireRecognizedUnrelatedSale || exception then 0 else
    match x.usage with
    | .noUse => 0
    | .former => x.carriedLoss-(x.allocableIncome-x.expenseIncludingAllocatedInterest)
    | .currentlyExempt => gross-x.allocableIncome
  BeforePassive.mk s e r p exception (gross-limited) limited

def checkedLoss (x : Opportunity) := x.confirmedStatutoryScopeAndAllLeaseDates &&
  x.tenancy.atExercise ≤ x.tenancy.supportMaximumEver && x.tenancy.durationMonths > 0 &&
  x.tenancy.lesseeLossAtZeroBP ≤ 10000 && x.tenancy.supportAuthorizedBP ≥ 2000 &&
  x.tenancy.supportAuthorizedBP ≤ 5000 &&
  (x.carriedLoss == 0 || (x.usage != .noUse && !(loss x).leaseExcepted))

def before469 : Article "US:470" := ⟨direct checkedLoss loss⟩

theorem kept (x : Opportunity) :
    (loss x).expenseThrough470 + (loss x).held =
      x.expenseIncludingAllocatedInterest+x.carriedLoss := by
  simp only [loss]; split <;> cases x.usage <;> simp <;> omega

def exemptLease (x : Opportunity) : Except String BeforePassive := do
  if !checkedLoss x then throw "Verify tenancy, authorized security and option terms for all dates, related parties and loss basis"
  return loss x

def leaseCase (n : Nat) (withOption := false) : Opportunity :=
  ⟨.currentlyExempt,⟨n,96,false,if withOption then some 400000 else none,
     500000,2000,100000,100000,0,95000,100000,false,0,false⟩,
     50000,82000,0,false,true⟩

theorem short_not_universal :
    (loss (leaseCase 60)).held = 0 ∧ (loss (leaseCase 61)).held = 32000 ∧
    (loss (leaseCase 60 true)).held = 32000 := by decide +kernel

end TaxLaw.Accounts
