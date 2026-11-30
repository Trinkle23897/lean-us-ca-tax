import TaxLaw.CompanyBusinessTests
import TaxLaw.AffiliatesAndRetirement

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

def employeesOfAffiliateRows (foreign : Bool) (q : AffiliatedPay) : List Finding :=
  let status := RetirementLaw.employment foreign q
  let a := q.employeeOfUnit
  let d := status.join
  let apply := instructionIf d.isSome
  let pay := optionalAmount (d.map (·.payFor401a5And404))
  let rate := optionalAmount (d.map (·.basicOrRegularRate))
  let enterprise := a.domesticParentAndSubsidiary && a.votingInterestBP ≥ 8000
  let observed := a.threeYearGross > 0 && enterprise
  List.flatten [
    [apply "Deem employee of the plan sponsor." ++ reviewIf status.isNone "Verify plan and subsidiary years and income."],
    if foreign then [instructionIf a.foreignAffiliateAmericanEmployerWith3121l "Covered affiliate under American employer agreement."] else [],
    [instructionIf a.planNamesClass "Express plan coverage of citizen or resident class.",
     instructionIf a.otherFundedEmployer "Another person's funded deferred arrangement for the same remuneration bars treatment."],
    if foreign then [] else
      [instructionIf enterprise "Test each domestic subsidiary separately.",
       apply "Eligible domestic subsidiary for this year.",
       ratioIf enterprise a.votingInterestBP 10000,
       ratioIf observed a.foreignSource a.threeYearGross ++ instructionIf observed "At least 95% foreign over three years or shorter existence through preceding or coincident unit close.",
       ratioIf observed a.activeBusiness a.threeYearGross ++ instructionIf observed "At least 90% active business over same period.",
       instructionIf (enterprise && !observed && a.reasonableExpectationFirstIncomeYear) "No gross income. Use reasonable first-income-year expectation.",
       instructionIf enterprise "Domestic owner of at least 80% of vote is parent."],
    [apply "Apply §§401(a)(4) and 410(b).",
     instructionIf (d.any (·.highlyCompensatedAtParent)) "Highly compensated with respect to sponsor.",
     pay ++ apply "Test §414(q) status at sponsor."],
    if foreign then [apply "Apply §401(a)(5).",pay ++ rate, optionalAmount (d.bind (·.treatedAsEmployeePaid3101))]
    else [pay ++ rate],
    [instructionIf true "Former subsection (c) has no operative rule.",
     apply "Allocate §404 deduction to employing unit.",
     optionalAmount (d.map (·.allowedOtherTaxpayers)),optionalAmount (d.map (·.actualEmployerDeduction)),
     pay,optionalDate (d.map (·.actualEmployerTaxYearEnds)),
     apply "Extend deemed employee status.",apply "Use for §72(f) contribution basis.",apply "Use for estate inclusion under §2039."]]
end TaxLaw.CorporateEarningsLaw
