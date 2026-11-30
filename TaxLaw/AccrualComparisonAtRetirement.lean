import TaxLaw.ProtectionOfPensionBenefits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def pensionGrowthRows (q : OwnershipOfPension) : List Finding :=
  let v := q.vesting
  let x := q.accrual
  let d := v.definedBenefit
  let hybrid := d && v.applicableDB411a13
  let insurance := d && x.exclusiveContracts412e3AndCashTest
  let retire := d && v.ageNowInMonths ≥ planRetirementMonth v
  let special := d && afterConversion x
  let rates := x.creditRatesEndingAtTermination
  let rule := instructionIf d
  let mix := instructionIf hybrid
  let e := v.employment
  [amountIf d (earlyFullPension x) ++ instructionIf (d && x.accruedAnnual ≥ earlyFullPension x) "Meets 3% method for tested participant.",
   shareIf d (3*x.hypotheticalEarliestFullAnnual) 100,
   ratioIf d (min 400 x.participationMonths) 12,
   rule "Use highest consecutive compensation period up to ten years and hold other factors constant.",
   instructionIf (d && noBackLoading x) "Reaches normal benefit with no later rate above four thirds of any earlier rate.",
   rule "Project current amendments throughout.",
   rule "Disregard changes affecting no actual or possible participant.",
   rule "Ignore early payment availability.",
   rule "Hold external benefit factors constant.",
   optionalAmount ((linearShareAccrual x).filter (fun _ => d)) ++ rule "Fraction of annual benefit at current compensation using at most ten latest years.",
   amountIf d (priorAccrualFloor x),
   amountIf d x.beforeSectionOldBenefit,
   shareIf d x.beforeSectionNewMethodBenefit 2,
   instructionIf (d && x.firstTwoYearsServiceExempt) "Permissible two-year initial accrual delay.",
   instructionIf insurance "Insurance exception satisfied.",
   instructionIf insurance "Exclusive insurance funding.",
   instructionIf insurance "§412(e)(3)(B) and (C) terms met.",
   instructionIf insurance "Accrued benefit at least contract surrender value.",
   instructionIf (d && x.ageServiceReducesPriorProtectedBenefit) "Prohibit reduction due to age or service.",
   rule "Temporary bridge may not exceed Social Security.",
   rule "Bridge must terminate when Social Security begins.",
   instructionIf (d && x.unlawfulAgeRateReduction) "Prohibited age-based cessation or reduced accrual.",
   rule "Age-neutral benefit or service limits permitted.",
   instructionIf retire "Normal retirement age attained.",
   instructionIf retire "Credit actuarial equivalent of in-service distributions.",
   instructionIf retire "Before commencement credit required actuarial increase for delay.",
   instructionIf retire "Apply coordinating regulations.",
   rule "Early retirement subsidy may be ignored for age test.",
   rule "Apply coordination regulations.",
   instructionIf (!d && x.unlawfulAgeRateReduction) "Prohibited age-based allocation cessation or reduction.",
   instructionIf (!d) "Apply benefit-age regulation analogs.",
   instructionIf (!d) "Apply statutory coordination rules.",
   instructionIf (!x.maintainsRequiredAccounts) "Required separation of accounts missing.",
   rule "Separately account for voluntary employee accruals.",
   instructionIf (!d) "Separate accrued account per employee.",
   countIf true x.participationMonths ++ instructionIf true "Reasonable consistent service and participation measure.",
   instructionIf (fullServiceYear e) "At least ratable full-time benefit for qualifying part-time service.",
   instructionIf (!fullServiceYear e) "Below 1,000 hours service omission permitted subject to special equivalences.",
   instructionIf e.seasonalEquivalenceMet "Apply seasonal service equivalent.",
   countIf (e.maritimeDays ≥ 125) 1000,
   instructionIf (d && x.similarlySituatedYoungerValue.any (· ≤ x.accruedAnnual)) "Satisfies comparison to tested younger participant.",
   rule "Compare participants identical except age.",
   rule "Exclude subsidized early retirement portion.",
   rule "Measure annual normal benefit, hypothetical account or accumulated final-pay value under plan.",
   instructionIf (hybrid && !x.variableCreditIsMarketAndPrincipalProtected) "Check market return and permitted guarantees.",
   mix "Negative credits cannot reduce principal below total contributions.",
   mix "Apply Secretary's market-rate guidance.",
   optionalDate (x.conversionDate.filter (fun _ => special)),
   amountIf special (x.preConversionPlusApplicableSubsidy+x.postConversionValue),
   amountIf special x.preConversionPlusApplicableSubsidy,
   amountIf special x.postConversionValue,
   instructionIf special "At retirement include earlier subsidy once eligibility conditions met.",
   instructionIf special "Apply plan conversion definitions.",
   instructionIf special "Amendment converting to hybrid design.",
   rule "Coordinate employer plans offsetting each other's benefits.",
   mix "Apply anti-avoidance rules.",
   mix "Use §411(a)(13)(C) definition.",
   instructionIf (hybrid && !x.planTerminationTablesAndRateValid) "Termination protection failure.",
   ratioIf (hybrid && rates.length == 5) rates.sum 50000,
   mix "Use termination mortality and interest terms, averaging variable rates over five years.",
   rule "Permitted §401(a) offsets.",
   rule "Permitted §401(l) disparities.",
   rule "Permitted indexing subject to floor.",
   instructionIf x.negativeIndexOtherThanVariableAnnuity "No indexing protection below unindexed benefit except variable annuities.",
   rule "Recognized periodic investment index or method.",
   rule "Apply subsection (d)(6) subsidy definitions.",
   amountIf d x.accruedAnnual,
   ratioIf (hybrid && x.projectedInterestBP.isSome) (min 600 (x.projectedInterestBP.getD 0)) 10000 ++ mix "Project reasonable variable interest no higher than 6%."]
end TaxLaw.CorporateEarningsLaw
