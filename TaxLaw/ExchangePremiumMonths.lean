import TaxLaw.ExchangePlanOffers

namespace TaxLaw.IncomeDeductionsLaw
open Lean

/-- A candidate for the monthly §36B(b)(3)(B) benchmark. Prices for the
    credited people use age and the approved rating area, before wellness
    discounts. Supply the Marketplace figure for a missing or incomplete list. -/
structure SilverQuote where
  identifier : Nat
  sameExchangeAndRatingArea : Bool
  silverIndividualMarketQHP : Bool
  selfOnly : Bool
  ageOnlyPrice : Nat
  additionalBenefits : Nat
  requiredDentalAdjustment : Nat
  deriving Repr, ToJson, FromJson

def silverPrice (q : SilverQuote) :=
  q.ageOnlyPrice - q.additionalBenefits + q.requiredDentalAdjustment

inductive BenchmarkPrice where
  | marketplace (netDollars : Nat)
  | available (prices : List SilverQuote) (complete : Bool)
  deriving Repr, ToJson, FromJson

def includePrice (least : Nat × Nat) (price : Nat) : Nat × Nat :=
  (min least.1 price, min least.2 (max least.1 price))

theorem two_smallest (a b c : Nat) (hab : a ≤ b) :
    (includePrice (a,b) c).1 ≤ (includePrice (a,b) c).2 ∧
    (includePrice (a,b) c).1 + (includePrice (a,b) c).2 + max b c = a + b + c := by
  simp only [includePrice]
  omega

def secondSilver (self : Bool) : BenchmarkPrice → Option Nat
  | .marketplace n => some n
  | .available prices complete => do
    let offers := prices.filter fun q =>
      q.sameExchangeAndRatingArea && q.silverIndividualMarketQHP && q.selfOnly == self
    guard (complete && (offers.map SilverQuote.identifier).eraseDups.length == offers.length &&
      offers.all (fun q => q.additionalBenefits ≤ q.ageOnlyPrice))
    let a::b::rest := offers.map silverPrice | none
    return (rest.foldl includePrice (min a b, max a b)).2

structure CreditMonth where
  premiumBeforeExtras : Nat
  planExtraBenefits : Nat
  stateExtraBenefits : Nat
  includedPediatricDental : Nat
  grossSilver1095A : Nat
  advance : Nat
  nonlawfulEnrolled : Nat
  attributablePremium : Nat
  benchmarks : BenchmarkPrice
  onlySelfPurchased : Bool
  oneSpouseDisqualifiedAndNoLawfulDependent : Bool
  throughExchangeAndQHP : Bool
  catastrophic : Bool
  firstDayOrRecognizedException : Bool
  paidOrSufficientToRetainCoverage : Bool
  lawfulPresentAndExpectedForPeriod : Bool
  otherNonIndividualMEC : Bool
  jobPlans : List JobCoverage
  hra : Option SmallEmployerHRA
  deriving Repr, ToJson, FromJson

def grossQualifiedPremium (m : CreditMonth) :=
  m.premiumBeforeExtras - (m.planExtraBenefits + m.stateExtraBenefits) + m.includedPediatricDental
def selfPrice (singleWithoutDependents : Bool) (m : CreditMonth) :=
  singleWithoutDependents || m.onlySelfPurchased || m.oneSpouseDisqualifiedAndNoLawfulDependent
def applicableSilver (alone : Bool) (m : CreditMonth) := secondSilver (selfPrice alone m) m.benchmarks
def coveredExchange (hi : Nat) (m : CreditMonth) :=
  m.throughExchangeAndQHP && !m.catastrophic && m.firstDayOrRecognizedException &&
    m.paidOrSufficientToRetainCoverage && m.lawfulPresentAndExpectedForPeriod &&
    !m.otherNonIndividualMEC && !m.jobPlans.any (barsCredit hi) &&
    !(m.hra.any (affordableHRA hi))
def validateCreditMonth (alone : Bool) (people : Nat) (m : CreditMonth) :=
  m.nonlawfulEnrolled ≤ people && (m.lawfulPresentAndExpectedForPeriod → m.nonlawfulEnrolled < people) &&
    (m.nonlawfulEnrolled == 0 → m.attributablePremium == 0) &&
    (m.nonlawfulEnrolled > 0 → m.throughExchangeAndQHP && !m.catastrophic) &&
    (m.throughExchangeAndQHP && !m.catastrophic && !m.lawfulPresentAndExpectedForPeriod →
      m.nonlawfulEnrolled > 0) &&
    m.planExtraBenefits + m.stateExtraBenefits ≤ m.premiumBeforeExtras &&
    m.attributablePremium ≤ grossQualifiedPremium m && m.advance ≤ grossQualifiedPremium m &&
    m.jobPlans.all (fun p => p.employerPlanShareBps ≤ 10000) &&
    m.hra.all validHra && (applicableSilver alone m).isSome

/-- The enrollment premium (column a) includes tax-family members with other
    MEC. The benchmark (column b) uses the coverage family. Reduce the former
    for nonlawful members; the latter is already priced without them. -/
def crediblePremium (hi : Nat) (alone : Bool) (m : CreditMonth) : Marketplace.Premium :=
  ⟨grossQualifiedPremium m - m.attributablePremium, (applicableSilver alone m).getD 0,
   coveredExchange hi m, m.advance⟩
def eligibleCredit (hi contribution : Nat) (alone applicable : Bool) (m : CreditMonth) :=
  if applicable then
    adjustForHRA hi (Marketplace.monthly contribution (crediblePremium hi alone m)) m.hra
  else 0

theorem premium_cap_with_reimbursement (hi share : Nat) (alone qualifies : Bool) (m : CreditMonth) :
    eligibleCredit hi share alone qualifies m ≤ grossQualifiedPremium m - m.attributablePremium := by
  unfold eligibleCredit
  split
  · exact Nat.le_trans (reimbursement_does_not_increase_credit ..)
      (Marketplace.monthly_ceiling share _).1
  · omega

/-- Pub. 974 Worksheet B, lines 3, 9 and 10. The excess with the full
    benchmark is subtracted, avoiding a second charge for the same advance. -/
def extraRepaymentRoom (share credit : Nat) (m : CreditMonth) :=
  if m.nonlawfulEnrolled == 0 then 0
  else if !m.lawfulPresentAndExpectedForPeriod then m.advance
  else
    let unreduced := min (grossQualifiedPremium m) (m.grossSilver1095A - share)
    (m.advance - credit) - (m.advance - unreduced)

theorem extra_is_bounded (s c : Nat) (m : CreditMonth) :
    extraRepaymentRoom s c m ≤ m.advance := by unfold extraRepaymentRoom; split <;> grind

def quoteAt (id price : Nat) : SilverQuote := ⟨id,true,true,false,price,0,0⟩
theorem tied_prices_distinct_plans :
    secondSilver false (.available [quoteAt 1 850,quoteAt 2 850,quoteAt 3 901] true) = some 850 ∧
    secondSilver false (.available [quoteAt 1 850,quoteAt 1 850] true) = none ∧
    secondSilver true (.available [quoteAt 1 850,quoteAt 2 910] true) = none := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
