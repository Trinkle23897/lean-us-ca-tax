import TaxLaw.TaxableLifeAndTermPayments

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California

/-- Distinct contribution categories, measured for the current owner's interest. -/
structure EmployeeInvestment where
  employeeCostIncludingOwnerInsurance : Nat := 0
  employerContributionIncludible : Nat := 0
  employerExcludedIfDirect : Nat := 0
  post1962Section911 : Nat := 0
  saved1962PlanOrMissionary : Nat := 0
  deducted404WhileSelfEmployed : Nat := 0
  ownerInsuranceCost : Nat := 0
  purchasePriceWithoutCarryover : Option Nat := none
  excludedPrior : Nat := 0
  firstPeriod : Option Date := none
  taxableDischargeSum : Nat := 0
  daysToChooseAnnuity : Option Nat := none
  interestOnHeldFunds : Nat := 0
  faceAmountCertificateIssued : Nat := 0
  lifePurchased403a : Bool := false
  lifeHeldExempt401ForParticipant : Bool := false
  deductibleOrTrustIncomeUsedForProtection : Nat := 0
  deathProceeds : Option Nat := none
  surrenderAtDeath : Nat := 0
  priorFiveYearOwnerOrSuccessor : Bool := false
  taxableAboveFormula401Or403a : Nat := 0
  spouseOrderPV : Nat := 0
  otherBenefitsPV : Nat := 0
  militaryAnnuity : Nat := 0
  militaryConsideration122AndFormer101 : Nat := 0
  priorMilitaryExclusions : Nat := 0
  deductible219 : Nat := 0
  deductibleGains : Nat := 0
  deductibleLossExpenseAndPastPayments : Nat := 0
  lifePurchasedFromDeductibles : Nat := 0
  payment : Nat := 0
  otherCredits : Nat := 0
  planSpecifiedAllocation : Option Nat := none
  deriving Repr, FromJson, ToJson

def excludedIfPaidDirectly (q : EmployeeInvestment) :=
  q.employerExcludedIfDirect - (q.post1962Section911-q.saved1962PlanOrMissionary)

def employeeCost72 (q : EmployeeInvestment) :=
  q.purchasePriceWithoutCarryover.getD 0 +
  (q.employeeCostIncludingOwnerInsurance - q.deducted404WhileSelfEmployed - q.ownerInsuranceCost) +
  q.employerContributionIncludible + excludedIfPaidDirectly q

def employeeInvestmentRules (q : EmployeeInvestment) : List Finding :=
  let paid := employeeCost72 q
  let remaining := paid - q.excludedPrior
  let purchase := q.purchasePriceWithoutCarryover.isSome
  let direct := excludedIfPaidDirectly q
  let denied := q.employerExcludedIfDirect-direct
  let counted := q.employerContributionIncludible+direct
  let option := q.daysToChooseAnnuity.any (· ≤ 60) && q.taxableDischargeSum > 0
  let life := q.lifePurchased403a || q.lifeHeldExempt401ForParticipant
  let died := q.deathProceeds.isSome
  let owner := q.priorFiveYearOwnerOrSuccessor
  let order := q.spouseOrderPV > 0
  let military := q.militaryAnnuity > 0
  let accumulated := q.deductible219+q.deductibleGains-q.deductibleLossExpenseAndPastPayments
  [amountIf true q.employerContributionIncludible ++ amountIf true counted,
   amountIf true q.employerContributionIncludible,
   amountIf true direct,
   amountIf true denied ++ instructionIf true "Subtract post-1962 section 911 amounts except pre-1963 service covered March 12, 1962 or qualifying foreign missionary credits.",
   instructionIf purchase "Use the transferee's investment for the purchased noncarryover interest.",
   amountIf purchase paid,
   amountIf purchase q.excludedPrior,
   optionalDate (if purchase then q.firstPeriod else none),
   instructionIf purchase "Include the transferee's beneficiary and estate.",
   instructionIf option "Defer consideration of the full-discharge payment.",
   amountIf option q.taxableDischargeSum,
   countIf option (q.daysToChooseAnnuity.getD 0),
   instructionIf option "Only a sum otherwise taxable under 72(e)(1) calls for this deferral.",
   amountIf (q.taxableDischargeSum > 0) (if option then 0 else q.taxableDischargeSum),
   instructionIf false "Repealed.",
   amountIf (q.interestOnHeldFunds > 0) q.interestOnHeldFunds,
   instructionIf false "Repealed.",
   instructionIf (q.faceAmountCertificateIssued > 1954) "Include the face-amount certificate as an endowment contract.",
   instructionIf false "Repealed.",
   amountIf true paid,
   amountIf true remaining,
   amountIf true remaining,
   amountIf true q.deducted404WhileSelfEmployed ++ amountIf true q.ownerInsuranceCost ++ instructionIf true "Treat deductible self-employed amounts as employer contributions. Omit allocable owner-employee insurance cost.",
   instructionIf life "Apply the plan life policy protection and death proceeds rules.",
   instructionIf q.lifePurchased403a "Policy purchased under section 403(a).",
   instructionIf q.lifeHeldExempt401ForParticipant "Include exempt trust policies benefiting the participant or beneficiary.",
   amountIf life q.deductibleOrTrustIncomeUsedForProtection,
   amountIf (life && died) q.surrenderAtDeath ++ amountIf (life && died) (q.deathProceeds.getD 0-q.surrenderAtDeath) ++ instructionIf (life && died) "Treat cash surrender as a plan payment and the excess under section 101.",
   instructionIf false "Repealed.",
   amountIf owner q.taxableAboveFormula401Or403a,
   shareIf owner q.taxableAboveFormula401Or403a 10,
   instructionIf owner "Include a section 416 five-percent owner during any of the preceding five plan years and a successor.",
   instructionIf true "Include section 401(c) owners, specified self-employed workers and IRA beneficiaries in the owner rules.",
   instructionIf true "Require prescribed proof of a medically determinable fatal or long-continued indefinite impairment preventing substantial gainful activity.",
   instructionIf false "Repealed.",
   instructionIf false "Repealed.",
   shareIf order (remaining*q.spouseOrderPV) (q.spouseOrderPV+q.otherBenefitsPV),
   amountIf military (q.militaryAnnuity-(q.militaryConsideration122AndFormer101-q.priorMilitaryExclusions)) ++ instructionIf military "Recover aggregate cost first, including pre-1966 exclusions, for chapter 73 military annuities.",
   amountIf true q.deductible219 ++ instructionIf true "Treat the deductible voluntary contributions as tax-deferred employer amounts despite section 414(h).",
   instructionIf false "Repealed.",
   instructionIf (q.deductible219 > 0) "Apply the loan and pledge rules without the ordinary loan exception.",
   amountIf (q.deductible219 > 0) (min accumulated q.lifePurchasedFromDeductibles),
   instructionIf (q.deductible219 > 0) "Use regulatory attribution for rollovers under sections 402, 403, 408 and 457.",
   amountIf true accumulated,
   amountIf true q.deductible219 ++ instructionIf true "Use allowable section 219 qualified voluntary payments after 1981 in post-1981 years for taxable years beginning before 1987.",
   amountIf true accumulated,
   amountIf true q.deductibleGains,
   amountIf true q.deductibleLossExpenseAndPastPayments,
   instructionIf true "Refer to the current plans described in 72(p)(3)(A)(i).",
   instructionIf true "Include governmental plans under 72(p)(3)(B).",
   amountIf (q.deductible219 > 0) (min accumulated (q.planSpecifiedAllocation.getD (q.payment-q.otherCredits)))]

def returningMissionary (saved : Nat) : EmployeeInvestment :=
  {employeeCostIncludingOwnerInsurance := 12000, ownerInsuranceCost := 500,
   employerContributionIncludible := 1500, employerExcludedIfDirect := 22000,
   post1962Section911 := 18000, saved1962PlanOrMissionary := saved}

theorem foreign_service_credit_requires_exception :
    employeeCost72 (returningMissionary 0) = 17000 ∧
    employeeCost72 (returningMissionary 18000) = 35000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
