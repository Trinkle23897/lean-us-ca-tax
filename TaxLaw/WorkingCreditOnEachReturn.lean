import TaxLaw.CreditsForWorkAndCare

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open FilingCredit (CreditCA)

def creditFactor25 (q : BenefitFilings) : EstimateLine :=
  [clause q.budget.authorized False (.rate (FilingCredit.effectiveBp q.budget) 10000)]
def alienProvision (q : BenefitFilings) (c : CreditCA) : EstimateLine :=
  taxLine ((settlement q c).any (fun v => v.allowed > 0))
    "Eligibility of an otherwise qualified undocumented claimant is authorized under 8 USC 1621(d)."

def earnedRowsCA (q : BenefitFilings) : List EstimateLine :=
  let x := q.work
  let rate := FilingCredit.primaryNominal x.counted
  let old := q.historicalTable
  let y := old.year
  let labor := y ≥ 2015 && y < 2017
  let reports := annualReport .earned
  let exempt := fun t => taxLine (FilingCredit.projectException y true t) "Implementation exempt."
  let award := (computedWork q).map (fun v => v.eitc.toNat)
  let lifted := FilingCredit.lifted q.familyIncomeForPoverty q.povertyThreshold (award.getD 0) q.estimatedFederalCredit
  let docs := FilingCredit.itinDuties q.usesItin q.requestedItinDocuments q.receivedSSN
  let recalculate := y ≥ 2020 && y ≤ old.firstWage15
  let prior := y ≥ 2020 && y > old.firstWage15
  [creditAmount25 q .earned,
   creditFactor25 q,
   baseLine q.budget.overrideBp.isNone 0,
   taxLine (!q.budget.authorized) "Credit inoperative without budget resources.",
   taxLine true "Apply the state table according to qualifying children.",
   [clause True False (.rate rate.1 10000)],
   baseLine true (FilingCredit.peak25 x.counted),baseLine true rate.2,
   taxLine true "Omit federal joint-return threshold enlargement.",
   taxLine (x.counted == 0 && x.daysResidence ≥ 183) "California abode for more than half the year.",
   taxLine (x.counted == 0 && (x.primaryAge ≥ 18 || x.eligibleSpouseAge.any (· ≥ 18)))
     "Minimum age met without qualifying children.",
   taxLine labor "Apply former earned-income definition.",
   taxLine labor "Wages must be subject to state withholding.",
   taxLine labor "Do not include self-employment under §32(c)(2)(A)(ii).",
   taxLine (y ≥ 2017) "Replace subdivision (c)(3).",
   taxLine (y ≥ 2017) "Include qualifying employee pay subject to Division 6 withholding.",
   taxLine (y ≥ 2017) "Include qualifying net self-employment under §32.",
   taxLine (x.counted > 0) "Qualifying child must satisfy the California abode test.",
   baseLine true (indexed25 4674) ++ baseLine (x.investmentIncome > indexed25 4674) 0,
   baseLine true (FilingCredit.peak25 x.counted),
   [clause (y == 2018) False (.rate (FilingCredit.firstCPI y old.juneAdjustmentBP).toNat 10000)],
   [clause (y == 2019) False (.rate (FilingCredit.firstCPI y old.juneAdjustmentBP).toNat 10000)],
   offset25 q .earned] ++
   regulations25 q .earned ++
  [welfare25 q .earned true,taxLine (y == 2015) "Apply the four special project exceptions.",
   exempt .sam481936or4945or49452,exempt .simm30,exempt .budget2015Section11,
   exempt .publicContract12101or121015or12102or121021,
   taxLine (y == 2015) "Update scope, cost and schedule in the next Enterprise Data to Revenue special project report.",
   taxLine true "FTB must measure poverty reduction annually in writing.",
   reports .claimReturns,reports .personsRepresented,reports .averageCredit,
   reports .distributionByDependentsAndBothIncomeRanges,
   reports .familiesLiftedByStateAndWithEstimatedFederalCredit ++
     taxLine (award.isSome && lifted.1) "State credit lifts this family out of deep poverty." ++
     taxLine (award.isSome && lifted.2) "Combined credits lift this family out of deep poverty.",
   reportTo .earned,taxLine true "California Earned Income Tax Credit.",
   taxLine (y ≥ 2016) "Apply the chapter 722 amendments."] ++
   amountsAndRates old x.counted 2017 ++ amountsAndRates old x.counted 2018 ++ amountsAndRates old x.counted 2019 ++
  [taxLine recalculate "First recalculation period.",taxLine recalculate "Index boundary and income figures.",
   taxLine recalculate "Phase percentage must produce zero credit at $30,000.",
   taxLine prior "Continue annual indexing.",taxLine prior "Carry the prior recalculated phase percentages.",
   taxLine true "Use the modified §32(m) numbers in 2025.",
   taxLine true "Remove the specified Social Security Act restrictions.",
   taxLine true "Accept an authorized ITIN or SSN.",
   taxLine q.usesItin "Apply duties to each eligible claimant, spouse or qualifying child using an ITIN.",
   taxLine (q.usesItin && q.requestedItinDocuments) "Submit both categories on request.",
   taxLine docs.vehicleCode128019AndRulesIdentification "Driver's license or identification card documentation under Vehicle Code §12801.9.",
   taxLine docs.identificationUsedToReportEarnings "Furnish the income-reporting identification.",
   taxLine docs.notifyFTBOnPrescribedTerms "Notify FTB of the new valid SSN.",
   alienProvision q .earned]

def reductionRows (q : BenefitFilings) (units : Nat) : List EstimateLine :=
  let h := q.historicalTable
  let mode := FilingCredit.reductionRule h.year h.firstWage15
  let limit := indexed25 26626
  [baseLine (mode == .original20) (20*((h.income-25000+99)/100)),
   taxLine (mode == .adjustedToCent) "Index the original $20 to cents in 2022.",
   taxLine (mode == .reuse2022) "Use the indexed 2022 rate.",
   baseLine (units > 0) (California.youthCredit q.work.earned units).toNat ++
     taxLine (units > 0) "2025 graduated amount before proration, subject to eligibility.",
   baseLine true limit]

def youngChildRows (q : BenefitFilings) : List EstimateLine :=
  let x := q.work
  let v := computedWork q
  let eligible := v.isSome && ParentLaw.allowedCA x && FilingCredit.effectiveBp q.budget > 0
  let child := x.youngChild && x.counted > 0
  let earned := ParentLaw.tableCA x > 0
  let zero := FilingCredit.zeroEarnings (ParentLaw.claimCA x)
  let low := indexed25 34602
  [creditAmount25 q .young, creditFactor25 q,baseLine true (indexed25 1154),
   baseLine (eligible && child) (indexed25 1154)] ++
   reductionRows q 1 ++
  [baseLine (!q.budget.authorized) 0,
   taxLine (eligible && child && (earned || zero)) "Eligible for one young child credit.",
   taxLine (eligible && earned) "State earned income credit allowed before proration.",
   taxLine (eligible && zero) "Nonpositive-earnings exception.",
   taxLine (eligible && x.earned ≤ 0) "Otherwise eligible except for the earned-income requirement.",
   baseLine (x.netLossBeforeLimits ≤ low) x.netLossBeforeLimits,
   baseLine (x.employeeCompensation ≤ low) x.employeeCompensation,
   baseLine true low,taxLine child "At least one qualifying child under six at year end."] ++
   regulations25 q .young ++
  [offset25 q .young,welfare25 q .young true,
   taxLine true "Yearly FTB poverty report on working families and young children.",
   annualReport .young .claimReturns,annualReport .young .qualifyingChildren,
   annualReport .young .averageCredit,reportTo .young,alienProvision q .young,
   taxLine (q.historicalTable.year ≥ 2022) "Amendments apply subject to the distinct reduction timetable."]

def earnedWithSavings (n : Nat) : BenefitFilings :=
  let q := workingFamily 7000
  {q with work := {q.work with investmentIncome := n, agi := 7000+n}}

def netWorkRefund (q : BenefitFilings) := (computedWork q).map fun s =>
  (FilingCredit.distribute (s.eitc+s.young+s.foster).toNat q.stateTaxBeforeTheseCredits q.otherOutstanding).refundFromTaxReliefAndRefundAccount

set_option maxRecDepth 20000 in
theorem savings_and_refunds :
    netWorkRefund (earnedWithSavings 4814) = some 3651 ∧
    netWorkRefund (earnedWithSavings 4815) = some 0 ∧
    netWorkRefund (workingFamily 0) = some 639 ∧
    netWorkRefund {(workingFamily 0) with budget := ⟨false,some 8500,0⟩} = some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
