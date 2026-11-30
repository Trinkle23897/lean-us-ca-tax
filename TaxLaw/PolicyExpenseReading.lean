import TaxLaw.LoansOnInsurance
import TaxLaw.EmploymentContributions

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def directExpenseRows (q : PolicyCosts) (v : Option DirectInsuranceCosts) : CreditRows :=
  let p := policyFacts264 q
  let keyLimit := Overhead.keyLimit p.officersAndEmployees
  let key := p.isEligibleOfficerOr20PctOwner && p.keyCount ≤ keyLimit
  let covered := q.ownerWithIndividualInsured
  let old := covered && q.purchased.stamp ≤ 19860620
  let limited := covered && !carryingBar p && (old || key)
  let single := Overhead.singlePremium p
  let systematic := p.systematicCashValueBorrowing && !single && p.acquired > 19630806
  let ready := v.isSome
  let t := v.getD ⟨0,0,0,0⟩
  let cost := t.deniedInterestCents+t.deniedCarryingCents
  let owner := twentyPercentOwner q.insured
  let company := match q.insured with | .corporatePercent .. => true | _ => false
  [[payInCents ready (cost+100*t.deniedPremium),requireReview (!ready) "Reconcile premiums, loan, reference months and group allocations"],
   [money ready t.deniedPremium],
   [payInCents (ready && single) cost],
   [payInCents (ready && systematic && !Overhead.fourOfSeven p) cost],
   [payInCents (ready && covered && !old && !carryingBar p) t.deniedInterestCents],
   [clause ready False (.date q.purchased),note ready "Apply March 1954, August 1963 and June 1986 acquisition cutoffs"],
   [note p.annuity72s5Or72u "Except annuity premiums"],
   [note (q.contractKind == .annuity72s) "§72(s)(5) contract"],
   [note (q.contractKind == .annuity72u) "Contract subject to §72(u)"],
   [note single "Single premium purchase or carrying debt"],
   [countWhen q.substantiallyPaidInFourYears 4],
   [note q.substantialAdvanceAfter19540301 "Substantial premium deposit after March 1, 1954"],
   [note (systematic && Overhead.fourOfSeven p) "Exception from systematic-borrowing restriction alone"],
   [countWhen (systematic && p.unfinancedYearsAmongFirst7 ≥ 4) p.unfinancedYearsAmongFirst7],
   [money (systematic && q.allAffectedAnnualAmounts ≤ 100) q.allAffectedAnnualAmounts],
   [note (systematic && q.unforeseenSetback) "Unforeseen substantial income loss or obligation increase"],
   [note (systematic && q.tradeOrBusinessLoan) "Business indebtedness"],
   [note systematic "Restart seven-year test on substantial premium increase"],
   [money (covered && key) 50000,payInCents (ready && limited && !old) (Overhead.exceptionAmount p)],
   [payInCents (ready && limited) t.deniedInterestCents],
   [countWhen limited q.months.length],
   [note limited "Use Moody's applicable monthly corporates average yield"],
   [note old "Grandfathered debt remains subject to reference rate"],
   [countWhen (old && q.fixedRate) (q.purchased.stamp/100)],
   [countWhen (old && !q.fixedRate) 3,note (old && !q.fixedRate) "Look back from first month of period"],
   [countWhen (old && !q.fixedRate) q.variablePeriodMonths,
    note (old && !q.fixedRate) "Verify shorter-period election within 90 days of enactment and consent to revoke"],
   [countWhen true keyLimit,note key "Officer or qualified owner within numerical limit"],
   [countWhen true 5],[countWhen true (min 20 (q.totalOfficersAndEmployees/20))],
   [rateWhen owner 2000],
   [note (owner && company) "Direct stock or voting power test"],
   [note (owner && !company) "Capital or profits interest test"],
   [note key "Apply group stock and debt limits"],
   [note key "Controlled group is a single taxpayer"],
   [note key "Allocate one limit per insured across members"],
   [note true "Use aggregation under §§52(a),(b), 414(m),(o)"]]

def allocatedExpenseRows (q : InsuranceAccount) (v : Option InsuranceResult) : CreditRows :=
  let ready := v.isSome
  let applies := ready && !q.subchapterL
  let a := v.getD ⟨⟨0,0,0,0⟩,0,0,0,0,0,0⟩
  let total := a.adjustedAssetBase
  let count := fun (test : ContractValues → Bool) =>
    [countWhen applies (q.contracts.filter test).length]
  let owner := fun (c : ContractValues) => twentyPercentOwner c.statusWhenFirstCovered
  let attributed := q.contracts.any attributedContract
  [[payInCents applies a.deniedOnOtherCashCents,payInCents ready a.allowedCents,
    requireReview (!ready) "Verify full interest pool, policy values, other debt and adjusted denominator"],
   [fractional (applies && total > 0) (a.interestBaseCents*a.cashNumerator) (100*total)],
   [money applies a.cashNumerator,note applies "Numerator includes covered issues after June 8, 1997"],
   [money applies total],[money applies a.allUnborrowedValues],[money applies q.averageOtherAdjustedBases],
   [note applies "Average positive excess of adjusted contract value over policy loans"],
   [note applies "Start with cash surrender value before surrender charges"],
   [note applies "Reduce by amount borrowed against contract"],
   count (fun c => c.equalIntervalValues.any (!·.reasonable)) ++
     [note applies "If needed, use Treasury valuation or greater of statutory reserve and insurer liability"],
   count insuredBusinessException,
   count (fun c => insuredBusinessException c && owner c),
   count (fun c => insuredBusinessException c && !owner c),
   count (fun c => insuredBusinessException c && owner c && c.onlyAdditionalLifeIsSpouse),
   count (·.annuity72u),
   count excludedCashValue ++ [note applies "Remove excepted contracts from both parts of fraction"],
   [rateWhen applies 2000],count (·.separatelyTreatedMasterPolicy),
   count (fun c => c.heldByNaturalPerson && !attributedContract c),
   count attributedContract,count (·.soleProprietorOrEmployeeBeneficiary),
   [note attributed "Limit attributed loan-free value to the business benefit"],
   [note attributed "Apply issuer and policyholder reporting"],
   [note q.partnershipOrS "Apply at entity level"],
   [money applies q.debtWithDisallowedInterest264or265],
   [payInCents applies (q.separatelyDisallowed265Cents+a.direct.deniedInterestCents)],
   [money applies total,note applies "Subtract associated debt from denominator floored at zero"],
   [note applies "Determine disallowance before §263A capitalization"],
   [payInCents applies a.interestBaseCents,note applies "Determine interest before §§264(f), 265(b) and 291"],
   [note applies "Compute on controlled group"],
   [note q.subchapterL "Exclude subchapter L insurer from this rule and affiliated group"]]

inductive InsuranceExpenseQuestion where
  | insuranceFinancing (account : InsuranceAccount)
  deriving Repr, ToJson, FromJson

def insuranceExpensePlan : InsuranceExpenseQuestion → Plan CreditEffect
  | .insuranceFinancing q =>
    ⟨"US:264",directExpenseRows q.policy (directInsurance q.policy) ++
      allocatedExpenseRows q (insuranceDeduction q)⟩

abbrev financedPoliciesRule := readPlan insuranceExpensePlan
theorem financedPolicies_cases (k : String) (x : InsuranceExpenseQuestion) (v : Judgments CreditEffect) :
    resolve (financedPoliciesRule k) x = some v ↔ permits (financedPoliciesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
