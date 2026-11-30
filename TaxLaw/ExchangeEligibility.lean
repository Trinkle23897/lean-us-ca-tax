import TaxLaw.ExchangePremiumYear

namespace TaxLaw.IncomeDeductionsLaw
open Lean TaxCode.Individual CodeConstructionLaw

/-- Monthly method for the 2025 return. The second input addresses transition
    dates and the report on a selected offer independently of that return. -/
structure SpecialEnrollment where
  taxYear : Nat
  planYear : Nat
  incomeBasedSpecialPeriod : Bool
  recognizedEvent : Bool
  verificationOpenByAugust : Bool
  receivedOrApprovedWeek2021 : Bool
  compensation85b : Bool
  attestationAndEvidence : Bool
  deriving Repr, ToJson, FromJson

def incomeOnlyBar (t : SpecialEnrollment) :=
  t.planYear ≥ 2026 && t.incomeBasedSpecialPeriod && !t.recognizedEvent
def preverificationBar (t : SpecialEnrollment) := t.taxYear ≥ 2028 && !t.verificationOpenByAugust
def unemploymentRule (t : SpecialEnrollment) :=
  t.taxYear == 2021 && t.receivedOrApprovedWeek2021 && t.compensation85b && t.attestationAndEvidence

theorem separate_transition_dates :
    let t := SpecialEnrollment.mk 2026 2026 true false false true true true
    incomeOnlyBar t ∧ ¬incomeOnlyBar {t with planYear := 2025} ∧
    ¬incomeOnlyBar {t with recognizedEvent := true} ∧
    ¬preverificationBar {t with taxYear := 2027} ∧ preverificationBar {t with taxYear := 2028} ∧
    ¬unemploymentRule t ∧ unemploymentRule {t with taxYear := 2021} := by decide +kernel

structure PremiumReview where
  family : Household
  year : ExchangeYear
  otherSpouseClaimable : Bool
  agi : Int
  excluded911 : Nat
  taxableSocialSecurity : Int
  monthNumber : Nat
  offerNumber : Nat
  special : SpecialEnrollment
  deriving Repr, ToJson, FromJson

def reviewedYear (x : PremiumReview) :=
  validExchangeYear x.year x.family && 1 ≤ x.monthNumber && x.monthNumber ≤ 12 &&
    0 ≤ x.taxableSocialSecurity && x.taxableSocialSecurity ≤ x.family.socialSecurity
def selectedMonth (x : PremiumReview) :=
  (x.year.months[x.monthNumber-1]?).getD (regularExchange 0 0 0)
def premiumComputation (x : PremiumReview) :=
  premiumLines x.year x.family x.otherSpouseClaimable (x.agi+x.excluded911) x.taxableSocialSecurity

abbrev PremiumNorm := List (Norm Effect)
def premiumNote (yes exception : Bool) (message : String) : PremiumNorm :=
  [clause yes exception (.instruction message)]
def premiumValue (yes : Bool) (n : Nat) : PremiumNorm := [clause yes False (.dollars n)]
def premiumNumber (yes : Bool) (n : Nat) : PremiumNorm := [clause yes False (.count n)]

def premiumAmounts (x : PremiumReview) : List PremiumNorm :=
  let ok := reviewedYear x
  let m := selectedMonth x
  let w := (premiumComputation x).lines
  let hi := w.householdIncome
  let eligible := entitled2025 x.year x.family x.otherSpouseClaimable hi
  let self := loneTaxpayer x.family
  let p := crediblePremium hi self m
  let covers := ok && eligible && p.eligibleCoverageMonth
  let d := premiumNote
  let cost := premiumValue covers
  let splitBenefits := m.planExtraBenefits+m.stateExtraBenefits
  [[clause (ok && eligible) False (.dollars w.allowedEach.sum),
    clause (!ok) False (.review "Check the 12 coverage months, family, offers and benefit allocations.")],
   d true false "Calculate premium assistance by coverage month.",
   premiumValue ok w.allowedEach.sum, cost (Marketplace.monthly w.contributionEach p),
   cost p.enrolled, cost (p.silverBenchmark-w.contributionEach), cost p.silverBenchmark,
   cost w.contributionEach,
   d true false "Use the applicable percentage and the benchmark for the coverage family.",
   d true true "Use the ordinary indexed income tiers.",
   d true true "Adjust the preceding year's percentage for premium growth over income growth.",
   d true true "Add the excess over CPI growth if the post-2018 trigger is met.",
   d true true "The additional adjustment requires combined prior-year credits and reductions above 0.504% of GDP.",
   d true false "The 2025 return falls within the 2021–2025 enhanced-credit period.",
   d true false "Suspend indexing of the premium percentages in this period.",
   premiumNumber ok w.figureBP,
   cost p.silverBenchmark, d covers false "Price the benchmark through the same Exchange.",
   d covers false "Choose self-only or family coverage.",
   d covers (!selfPrice self m) "Use self-only coverage.",
   d (covers && self) false "Unmarried §1(c) filer without a dependent.",
   d (covers && !self && m.onlySelfPurchased) false "Only self-only coverage was purchased.",
   d covers (selfPrice self m) "Use family coverage.",
   d (covers && m.oneSpouseDisqualifiedAndNoLawfulDependent) false "Treat joint coverage as self-only.",
   d covers false "Use premiums adjusted only for age, before wellness discounts.",
   d (covers && splitBenefits > 0) false "Remove premiums allocated to additional benefits.",
   premiumValue (covers && m.planExtraBenefits > 0) m.planExtraBenefits,
   premiumValue (covers && m.stateExtraBenefits > 0) m.stateExtraBenefits,
   cost splitBenefits, cost m.includedPediatricDental]

def exchangeEligibility (x : PremiumReview) : List PremiumNorm :=
  let m := selectedMonth x
  let w := (premiumComputation x).lines
  let hi := w.householdIncome
  let ok := reviewedYear x
  let anOffer := ok && 0 < x.offerNumber && x.offerNumber ≤ m.jobPlans.length
  let offer := (m.jobPlans[x.offerNumber-1]?).getD (offerAt 0)
  let hra := m.hra.getD ⟨0,0,0,0⟩
  let hasHra := ok && m.hra.isSome
  let eligible := entitled2025 x.year x.family x.otherSpouseClaimable hi
  let d := premiumNote
  let t := x.special
  [d true false "Test taxpayer and coverage eligibility separately.",
   d ok (!eligible) "Applicable taxpayer for 2025.",
   d (ok && hi < w.povertyLine && x.year.legallyPresentButStatusBarsMedicaid) false
       "Apply the former §36B(c)(1)(B) exception through 2025.",
   d (ok && x.family.filing == .mfs) x.year.approvedSeparateException "Separate return bars the credit.",
   d (x.family.canBeClaimedAsDependent || x.otherSpouseClaimable) false "Another taxpayer can claim the individual.",
   d (ok && hi > 4*w.povertyLine) false "The 400% upper eligibility cutoff is suspended for 2025.",
   d true false "Test a coverage month.",
   d (ok && eligible) (!coveredExchange hi m) "Count this month.",
   d (ok && m.throughExchangeAndQHP && m.firstDayOrRecognizedException) m.catastrophic "Count timely Exchange enrollment.",
   d (ok && m.paidOrSufficientToRetainCoverage) false "Premium payment test met.",
   d (ok && (m.otherNonIndividualMEC || m.jobPlans.any (barsCredit hi))) false "Other MEC excludes coverage.",
   d true false "Use §5000A(f), with its individual-market exception.",
   d anOffer false "Check the applicable employer contribution and minimum value.",
   d (anOffer && unaffordable hi offer) offer.enrolled "Disregard an unaffordable offer.",
   d anOffer false "Use the eligible employer plan under §5000A(f)(2).",
   [clause (anOffer && unaffordable hi offer) offer.enrolled (.cents (requiredCost offer))],
   [clause (anOffer && offer.relatedIndividual) False (.cents offer.annualFamilyCents)],
   d (anOffer && !minimumValue offer) offer.enrolled "Disregard a plan below minimum value.",
   d (anOffer && offer.enrolled) false "Actual covered enrollment overrides both offer exceptions.",
   premiumNumber anOffer (contributionBps offer),
   d (ok && m.throughExchangeAndQHP) m.catastrophic "Qualified health plan under ACA §1301(a).",
   d (preverificationBar t) false "Exclude under the Exchange verification-process rule.",
   d (incomeOnlyBar t) false "Income-only special enrollment excludes this plan.",
   d t.incomeBasedSpecialPeriod false "The special period uses expected household income.",
   d (t.planYear ≥ 2026 && t.incomeBasedSpecialPeriod) t.recognizedEvent "No qualifying event or change.",
   d true false "Apply ACA §1251 to grandfathered plans.",
   d (hasHra && affordableHRA hi hra) false "Exclude the employee and affected family members.",
   premiumValue (hasHra && !affordableHRA hi hra)
       (eligibleCredit hi w.contributionEach (loneTaxpayer x.family) eligible m),
   d (hasHra && affordableHRA hi hra) false "QSEHRA is affordable.",
   [clause hasHra False (.fractionalDollars (unmatchedCost hra) (100*hra.monthsOffered))],
   [clause hasHra False (.cents hra.selfOnlySecondSilverCents)],
   [clause hasHra False (.fractionalDollars hra.selfOnlyBenefitCents (100*hra.monthsOffered))],
   [clause hasHra False (.fractionalDollars (902*hi) 120000)],
   d hasHra false "Use a qualifying arrangement under §9831(d)(2).",
   premiumNumber (hasHra && hra.monthsOffered < 12) hra.monthsOffered,
   premiumNumber hasHra 902]

end TaxLaw.IncomeDeductionsLaw
