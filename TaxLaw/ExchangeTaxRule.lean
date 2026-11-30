import TaxLaw.ExchangeEligibility

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def exchangeIncome (x : PremiumReview) : List PremiumNorm :=
  let fine := reviewedYear x
  let h := x.family
  let q := familyPolicy x.year
  let w := (premiumComputation x).lines
  let m := selectedMonth x
  let ss := h.socialSecurity-x.taxableSocialSecurity
  let singleMagi := x.agi + x.excluded911 + h.taxExemptInterest + ss
  let mixed := fine && m.nonlawfulEnrolled > 0
  let reduced := familyCount h - m.nonlawfulEnrolled
  let prorated := mixed && reduced > 0
  let small := Marketplace.poverty x.year.region reduced
  let d := premiumNote
  let a := premiumValue fine
  [d true false "Use the tax family's income and poverty line.",
   premiumNumber fine (familyCount h), a w.householdIncome,
   [clause fine False (.signedDollars singleMagi)],
   [clause fine False (.signedDollars q.incomeOfDependentsRequiredToFile)],
   premiumNumber fine x.year.dependents.length,
   premiumNumber fine (x.year.dependents.filter (·.requiredToFile)).length,
   [clause fine False (.signedDollars singleMagi)],
   a x.excluded911,a h.taxExemptInterest.toNat,a ss.toNat,a w.povertyLine,
   d fine false "Use the 2024 poverty guidelines for 2025 enrollment.",
   premiumNumber mixed m.nonlawfulEnrolled,
   premiumValue mixed m.attributablePremium,
   premiumNumber prorated w.percentLine5,
   d prorated false "Scale income and the poverty line together.",
   premiumNumber prorated reduced,
   [clause prorated False (.fractionalDollars (w.householdIncome*small) w.povertyLine)],
   premiumValue prorated small,premiumValue prorated w.povertyLine,
   premiumNumber prorated w.percentLine5,
   d fine (!m.lawfulPresentAndExpectedForPeriod) "Lawful presence holds and is expected throughout the credited period.",
   d true false "HHS consults Treasury and prescribes the least burdensome family and income calculations."]

def exchangeAdministration (x : PremiumReview) : List PremiumNorm :=
  let m := selectedMonth x
  let c := premiumComputation x
  let w := c.lines
  let t := x.special
  let d := premiumNote
  let fine := reviewedYear x
  let report := d m.throughExchangeAndQHP false
  let u := unemploymentRule t
  [premiumValue fine (w.allowedEach.sum-w.totalAdvanced),
   [clause fine False (.dollars c.excessTax),
    clause (t.taxYear ≥ 2026) False (.instruction "Repay the entire excess for tax years beginning after 2025.")],
   report "Exchange or its delegate reports to Treasury and the taxpayer.",
   report "Report coverage level and period.",
   report "Report the entire premium before credits or cost-sharing reductions.",
   report "Report combined advances and cost-sharing reductions.",
   report "Report names and TINs of covered persons, plus primary insured address.",
   report "Report eligibility facts and changes of circumstances.",
   report "Report information needed to identify excess payments.",
   d u false "The 2021 unemployment rule applies.",
   d u (x.family.filing == .mfs && !x.year.approvedSeparateException) "Treat as applicable taxpayer under the special rule.",
   d u false "Disregard income over 133% of the applicable 2021 poverty line.",
   d (t.taxYear == 2021) (!t.compensation85b) "Count §85(b) unemployment compensation.",
   d (t.receivedOrApprovedWeek2021 && t.taxYear == 2021) (!t.attestationAndEvidence) "Substantiation test met.",
   d u false "Retain the joint-return requirement.",
   d u false "Use full income for both employer-plan and QSEHRA affordability.",
   d true false "Treasury prescribes necessary regulations.",
   d true false "Coordinate allowed credit and advance credit payments.",
   d true false "Prescribe reconciliation rules for changes in filing status."]

inductive ExchangeQuery where
  | premiumAssistance (x : PremiumReview)
  deriving Repr, ToJson, FromJson

def exchangePlan : ExchangeQuery → Plan Effect
  | .premiumAssistance x =>
      ⟨"US:36B", premiumAmounts x ++ exchangeEligibility x ++ exchangeIncome x ++ exchangeAdministration x⟩

abbrev premiumEligibilityRule := readPlan exchangePlan
theorem premiumEligibility_cases (k : String) (x : ExchangeQuery) (v : Judgments Effect) :
    resolve (premiumEligibilityRule k) x = some v ↔ permits (premiumEligibilityRule k) x v :=
  prescribed_effect _ _ _

def premiumTaxRule (k : String) (q : ExchangeReturn) : Option (Resolution PremiumBill) :=
  if k == "US:36B" then (exchangeTax q).map fun r => .onlyWhen true r r else none
theorem premiumTax_cases (k : String) (x : ExchangeReturn) (v : PremiumBill) :
    resolve (premiumTaxRule k) x = some v ↔ permits (premiumTaxRule k) x v :=
  prescribed_effect _ _ _

def exchangeReview : PremiumReview :=
  ⟨exchangeFamily.individual.base.household,exchangeFamily.year,false,85800,0,0,1,0,
    ⟨2025,2025,true,false,false,false,false,false⟩⟩

def employerOffer (annualCents : Nat) : ExchangeReturn :=
  let h := {California.Examples.worker with wages := 50000}
  let m := {(regularExchange 700 690 310) with jobPlans := [offerAt annualCents]}
  let months := List.replicate 6 m ++ List.replicate 6 {m with benchmarks := .marketplace 710}
  ⟨ResidencyFlow.blank h .resident,⟨.continental,[],months,false,false,false,true⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem one_cent_on_both_returns :
    let joint := fun cents => (exchangeTax (employerOffer cents)).map fun b =>
      (b.computation.lines.allowedEach.sum,b.computation.excessTax,b.netRefundable,b.federalTax,b.stateTax)
    joint 451000 = some (0,1625,0,5500,1040) ∧ joint 451001 = some (5004,0,1284,2591,1040) := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
