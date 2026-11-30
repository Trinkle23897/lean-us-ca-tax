import TaxLaw.PlanLimitsUponReturnToWork

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
structure CombinedCoverage where
  countAtInception : Nat
  eligibilityTrustNoticeAndUniformity : Bool
  remainingWorkersPass : Bool
  cashBalanceTerms : Bool
  startAge : Nat
  payCredit : Nat
  finalAverage : Nat
  annualBenefit : Nat
  pay : Nat
  serviceYears : Nat
  deferrals : Nat
  matched : Nat
  matchFullyVested : Bool
  employerAccrualsFullyVested : Bool
  deriving Repr, ToJson, FromJson

def creditRate414 (age : Nat) :=
  if age ≤ 30 then 2 else if age < 40 then 4 else if age < 50 then 6 else 8

def match200 (c : CombinedCoverage) := min (100*c.deferrals) (4*c.pay)

def combinedCoveragePasses (c : CombinedCoverage) :=
  c.countAtInception ≤ 500 && c.eligibilityTrustNoticeAndUniformity && c.remainingWorkersPass &&
  (100*c.annualBenefit ≥ min 20 c.serviceYears*c.finalAverage ||
    (c.cashBalanceTerms && 100*c.payCredit ≥ creditRate414 c.startAge*c.pay)) &&
  c.matched*200 ≥ match200 c && c.matchFullyVested &&
  (c.serviceYears < 3 || c.employerAccrualsFullyVested)

def combinedPlanRows (c : CombinedCoverage) : List Finding :=
  let rule := instructionIf true
  let percent := min 20 c.serviceYears
  let ok := combinedCoveragePasses c
  [rule "Apply ordinary tax provisions separately to component plans subject to these exceptions.",
   rule "Define eligible combined plans.",
   instructionIf ok "Qualify for combined treatment.",
   rule "Test small-employer status when established.",
   rule "Pair defined benefit and an applicable defined contribution plan.",
   rule "Hold assets in one trust with clearly identified separate allocations.",
   rule "Require benefit, contribution, vesting and uniformity conditions.",
   countIf true c.countAtInception ++ instructionIf true "Substitute 500 for 50 in section 4980D(d)(2).",
   shareIf true (c.finalAverage*percent) 100 ++ instructionIf true "Use the highest aggregate consecutive period of at most five years.",
   ratioIf true percent 100,
   ratioIf true c.serviceYears 100,
   ratioIf true 20 100,
   shareIf c.cashBalanceTerms (c.pay*creditRate414 c.startAge) 100,
   rule "Credit service under 411(a)(4) through (6) regardless of deferrals.",
   rule "Require defined contribution terms.",
   rule "Automatically enroll under the prescribed election rules.",
   shareIf true (match200 c) 200,
   rule "Apply the specified ordinary safe harbor matching rules.",
   rule "Permit nonelective deposits without offsetting the mandatory match.",
   rule "Require vesting as follows.",
   rule "Vest the defined benefit fully after three service years.",
   rule "Use the specified defined contribution rules.",
   rule "Vest matches immediately.",
   rule "Vest other employer benefits fully after three years.",
   rule "Apply section 411 when consistent.",
   rule "Require uniform benefits, contributions, rights and features.",
   rule "Apply both nondiscrimination tests.",
   rule "Exclude Social Security integration.",
   rule "Compute minimum benefits and deposits without section 401(l).",
   rule "Meet 401(a)(4) and 410(b) separately disregarding 401(l).",
   rule "Do not aggregate with other plans.",
   instructionIf ok "Satisfy the deferral test under 401(k)(3)(A)(ii).",
   instructionIf ok "Meet the contribution requirement for section 401(m)(11) match relief.",
   instructionIf ok "Deem both components compliant with top-heavy rules.",
   rule "Determine automatic enrollment compliance.",
   rule "Require default and notices.",
   ratioIf true 4 100 ++ instructionIf true "Allow alternative rate or opting out.",
   rule "Satisfy notice conditions.",
   rule "Use both initial and annual notices.",
   rule "Cover each automatically enrolled employee.",
   rule "Explain alternate election and opt-out.",
   rule "Allow reasonable time before the first deferral.",
   rule "Explain rights and obligations reasonably before each year.",
   rule "Require accurate, comprehensive and understandable notices.",
   instructionIf ok "Do not use section 414(k) hybrid treatment.",
   instructionIf ok "Use one plan for section 6058 and 6059 reporting.",
   rule "Apply definitions.",
   rule "Require a cash-or-deferred feature in the defined contribution plan.",
   rule "Use section 401(k)(2) qualification."]

structure CharitablePlanTests where
  nonMultiDefinedBenefit : Bool := false
  ppa104AsModified : Bool := false
  allCharitableMultipleIn2010 : Bool := false
  charteredChildrenCharity2010 : Bool := false
  employeeStates2010 : Nat := 0
  medicalResearchMothersAndChildrenCharity2000 : Bool := false
  existedFromYear : Nat := 0
  effectiveOptOutElection : Bool := false
  permittedSameChurchTransaction : Bool := false
  churchBenefitBefore : Nat := 0
  churchBenefitAfter : Nat := 0
  fullyVestedAfter : Bool := false
  deriving Repr, FromJson, ToJson

def qualifiesCSEC (x : CharitablePlanTests) :=
  x.nonMultiDefinedBenefit && !x.effectiveOptOutElection &&
  (x.ppa104AsModified || x.allCharitableMultipleIn2010 ||
    (x.charteredChildrenCharity2010 && x.employeeStates2010 ≥ 40) ||
    (x.medicalResearchMothersAndChildrenCharity2000 && 0 < x.existedFromYear && x.existedFromYear ≤ 1938))

def pensionNonprofitRows (x : CharitablePlanTests) : List Finding :=
  let rule := instructionIf true
  let csec := qualifiesCSEC x
  let carry := x.permittedSameChurchTransaction && x.churchBenefitAfter ≥ x.churchBenefitBefore &&
    x.fullyVestedAfter
  [instructionIf csec "Recognize CSEC defined benefit status outside multiemployer plans.",
   rule "Include plans under 2006 Pension Protection Act section 104 as specially modified.",
   rule "Ignore section 104(a)(2).",
   rule "Ignore specified 2010 amendments.",
   rule "Ignore the CSEC displacement provision when testing coverage.",
   rule "Include multiple 501(c)(3) employers as of June 25, 2010.",
   rule "Alternatively test a qualifying children's institution at that date.",
   rule "Require section 501(c)(3) status.",
   rule "Require federal charter under title 36 subtitle II part B.",
   rule "Require employees in at least forty states.",
   rule "Require primary exempt services for children.",
   rule "Alternatively test the maternal and child institution as of January 1, 2000.",
   rule "Require section 501(c)(3) status.",
   rule "Require existence since at least 1938.",
   rule "Require direct or grant-based medical research.",
   rule "Require primary exempt services for mothers and children.",
   rule "Aggregate controlled employers under (b) and (c).",
   rule "Honor opt-out by the first post-2013 plan year end. Require Treasury consent to revoke.",
   instructionIf csec "End pension relief under amended section 104 on CSEC entry.",
   amountIf carry 0 ++ instructionIf carry "Exclude the qualified church transfer from income.",
   rule "Allow the same church's 401(a) or 403(b) benefits, vested or unvested, to move to 403(b).",
   rule "Allow same-church 403(b) benefits to move to 401(a).",
   rule "Allow qualifying church plan or annuity mergers.",
   amountIf carry x.churchBenefitAfter ++ instructionIf true "Preserve total benefit and vest it fully.",
   rule "Preserve plan or annuity qualification on permitted transactions.",
   rule "Use expanded church definitions.",
   rule "Include controlled or associated benefit administrators and exempt organizations.",
   rule "Include custodial and retirement income accounts.",
   rule "Measure accrued benefits by structure.",
   rule "Use accrued benefits under a defined benefit plan.",
   rule "Use the account balance otherwise."]

def combinedAtAge (age : Nat) : CombinedCoverage :=
  ⟨320,true,true,true,age,2000,120000,5400,100000,8,8000,2000,true,true⟩

theorem pay_credit_table_changes_after_age_thirty :
    combinedCoveragePasses (combinedAtAge 30) = true ∧
    combinedCoveragePasses (combinedAtAge 31) = false ∧
    combinedCoveragePasses {combinedAtAge 31 with payCredit := 4000} = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
