import TaxLaw.PensionAccrualMethods

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def vestingAndCashRows (q : OwnershipOfPension) : List Finding :=
  let v := q.vesting
  let e := v.employment
  let x := q.accrual
  let a := q.amendment
  let pass := employeeVestingPasses q
  let b := v.definedBenefit
  let y := countedVestingYears v
  let due := protectedVesting v
  let pay := v.immediatePayoutProposed
  let hybrid := b && v.applicableDB411a13
  let wd := v.withdrawal
  let back := wd.any (restoredOnRepayment b)
  let choice := a.changedSchedule && y ≥ 3
  let vest := instructionIf true
  let measured := fun (ok : Bool) => ratioIf ok due 100
  let changed := instructionIf a.changedSchedule
  List.flatten [[instructionIf (pass == some false) "Pension protections or vesting test failed." ++ reviewIf pass.isNone "Verify eligibility, schedule, service, benefit formulas, amendment loss and restoration duties." ++ measured (pass == some true),
   measured v.employeeContribution,
   measured b,
   measured (b && v.cliff),
   measured (b && !v.cliff),
   measured (!b),
   measured (!b && v.cliff),
   measured (!b && !v.cliff),
   vest "Permitted contingent conditions.",
   vest "Death forfeiture exception except required §401(a)(11) survivor.",
   vest "May suspend pension in designated reemployment.",
   vest "Single-employer suspension for work for maintainer.",
   vest "Multiemployer suspension for same industry, trade or craft, and geographic area.",
   vest "Apply Labor regulations to suspension.",
   vest "Permitted retroactive §412(d)(2) amendments.",
   instructionIf (wd.any (fun p => p.withdrawalOfMandatoryAmounts && vestedWithdrawalSafe p)) "Mandatory withdrawal forfeiture permitted within exception.",
   instructionIf back "Restore forfeiture on full timely repayment and defined benefit interest.",
   instructionIf (wd.any (·.proportionalPre1974Only)) "Proportional pre-September 2, 1974 forfeiture. No later mandatory contributions.",
   vest "Apply class-year withdrawals chronologically.",
   vest "Protect benefits at 50% vesting under §401(a)(19).",
   vest "Multiemployer pre-obligation service benefits may cease on employer withdrawal.",
   vest "Multiemployer hardship reductions.",
   vest "ERISA §4281 benefit reduction permitted.",
   vest "§418E or ERISA §4281 suspension permitted.",
   vest "Match forfeiture allowed for excess contributions, deferrals, aggregate contributions or permitted §414(w) withdrawal.",
   countIf true y,
   vest "May omit service before age 18.",
   vest "May omit periods of declined mandatory contributions.",
   vest "May omit service without plan or predecessor.",
   vest "Apply allowed break exclusions.",
   vest "May omit pre-1971 years absent three later years.",
   vest "May omit service previously disregarded by plan break rules.",
   vest "Multiemployer service exceptions.",
   vest "May omit service for withdrawn employer.",
   vest "ERISA §4203 complete withdrawal.",
   vest "Permitted §4205(b)(2)(A)(i) partial withdrawal accompanying representative decertification.",
   vest "Omit service after ERISA §4048 termination.",
   countIf (fullServiceYear e) 1,
   countIf true e.employmentHours,
   instructionIf e.seasonalEquivalenceMet "Seasonal equivalence recognized.",
   countIf (e.maritimeDays ≥ 125) 1000,
   instructionIf (newBreak e) "Twelve-month period with 500 or fewer hours.",
   instructionIf (e.priorConsecutiveBreaks > 0 && yearsAfter e == 0) "May omit prior years before year of return service.",
   instructionIf (v.creditForPrebreakBenefitsOnly && (!b || v.annuityContractsOnly) && e.priorConsecutiveBreaks ≥ 5) "May disregard subsequent years for prebreak employer-benefit percentage."],
    serviceCreditAndAbsence e,
    [amountIf true x.accruedAnnual,
   amountIf b x.accruedAnnual ++ instructionIf b "Measure annual normal retirement equivalent.",
   amountIf (!b) x.accruedAnnual ++ instructionIf (!b) "Account balance.",
   instructionIf (wd.any (fun z => !creditFromWithdrawnService b z)) "Earlier distributed service may be disregarded for accrual.",
   instructionIf (wd.any (fun z => z.terminatedAndEntireVestedPaid && z.earlierWithdrawn ≤ 7000)) "Full permitted termination distribution.",
   instructionIf (wd.any (·.earlierElectionOnTerminationOrOtherPermitted)) "Participant elected present value.",
   vest "Termination required absent permitted other elected circumstances.",
   instructionIf (wd.any (creditFromWithdrawnService b)) "Include service under restoration rule.",
   instructionIf (wd.any (·.lessThanAccruedValue)) "Covered withdrawal below full accrued value.",
   optionalDate (wd.bind (·.firstReemployment)),
   optionalAmount (wd.map (fun z => z.earlierWithdrawn+if b then z.requiredInterest else 0)),
   optionalDate (wd.bind pensionRepaymentLimit),
   optionalAmount (personallyEarnedBenefit q),
   countIf true (planRetirementMonth v),
   countIf true v.planNormalAge,
   countIf true (max 780 (v.ageAtAdmissionInMonths+60)),
   countIf true 65,
   countIf true (v.ageAtAdmissionInMonths+60),
   amountIf b (max x.normalAnnualExcludingMedicalAndDisability x.earlyAnnualExcludingTemporaryBridges),
   vest "Omit medical benefits.",
   vest "Omit disability up to qualified amount.",
   vest "Disability ceiling based on normal separation benefit. Omit qualifying early Social Security bridge.",
   vest "Bridge may not exceed Social Security benefit.",
   vest "Bridge ends at Social Security commencement.",
   changed "Preserve at least prior schedule vesting at later of adoption and effective date." ++ ratioIf a.changedSchedule a.oldVestingAtLaterOfAdoptionOrEffective 100,
   instructionIf (choice && !a.canChooseOldScheduleTimely) "Require reasonable post-adoption opportunity to elect old schedule.",
   instructionIf (consentNeededToClose v) "Need participant consent to immediate payout.",
   amountIf pay v.fullPresentValue ++ instructionIf pay "Value under §417(e)(3).",
   instructionIf v.dividend404k "§404(k) dividend exempt.",
   amountIf pay (v.fullPresentValue-v.electedExcludedRolloverPresentValue),
   vest "Former paragraph has no operative rule.",
   instructionIf hybrid "Applicable defined benefit valuation protection.",
   measured hybrid,
   instructionIf hybrid "Also for immediate cash, employee accrual and §417(e).",
   instructionIf hybrid "May use hypothetical balance or accumulated pay percentage as present value.",
   measured (hybrid && y ≥ 3),
   instructionIf hybrid "Apply hybrid plan definition.",
   instructionIf hybrid "Benefit expressed as hypothetical balance or accumulated percentage of final average compensation.",
   vest "Include regulatory plans of similar effect."]]
end TaxLaw.CorporateEarningsLaw
