import TaxLaw.AccrualComparisonAtRetirement

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def rightsAmendmentRows (q : OwnershipOfPension) : List Finding :=
  let v := q.vesting
  let a := q.amendment
  let d := v.definedBenefit
  let net := personallyEarnedBenefit q
  let total := q.accrual.accruedAnnual
  let db := instructionIf d
  let test := a.terminatedOrPartially || a.permanentlyStopsWithout412
  let esop := instructionIf a.onlyNondiscriminatoryESOPFormChange
  let transfer := instructionIf (!d && a.directDCTransferBothAuthorized)
  let form := instructionIf (!d && a.eliminatesOptionalForm)
  let allowed := amendmentPreservesBenefits v a
  [optionalAmount (net.map (total-·)),
   optionalAmount (net.filter (fun _ => !d)),
   optionalAmount (net.filter (fun _ => !d && q.employeeBalanceOrEquivalent.isSome)),
   shareIf (!d && q.employeeBalanceOrEquivalent.isNone && net.isSome) (total*q.employeeContributionsNet) (q.employeeContributionsNet+q.employerContributionsNet),
   optionalAmount (net.filter (fun _ => d)) ++ db "Annual benefit at normal retirement using determination-date §417(e)(3) interest.",
   amountIf d (q.employeeContributionsNet+q.earlierPlanInterest+q.annuallyCompoundedRequiredInterest),
   amountIf d q.employeeContributionsNet,
   amountIf d q.earlierPlanInterest,
   amountIf d q.annuallyCompoundedRequiredInterest,
   ratioIf d 120 100 ++ db "Apply to first-month §1274 mid-term rate from first affected plan year to valuation.",
   db "Use determination-date §417(e)(3) interest through normal retirement.",
   db "Include contributions required for participation or additional employer benefits.",
   db "Apply regulatory conversion factor adjustments.",
   db "Use actuarial equivalent for other forms.",
   instructionIf (employeeVestingPasses q == some true && !a.patternOfAbuseOrDiscriminatoryForfeiture) "§401(a)(4) vesting test met.",
   instructionIf a.patternOfAbuseOrDiscriminatoryForfeiture "A pattern of vesting abuse defeats deemed compliance.",
   instructionIf a.patternOfAbuseOrDiscriminatoryForfeiture "Test actual or expected discriminatory accrual or forfeiture separately.",
   instructionIf a.prohibitedBenefitsForDesignatedEmployee "Exclude designated prohibited early termination benefits.",
   instructionIf test "Qualification requires immediate protection.",
   instructionIf a.terminatedOrPartially "Full or partial termination.",
   instructionIf a.permanentlyStopsWithout412 "§412-exempt plan discontinued contributions.",
   instructionIf (test && !a.prohibitedBenefitsForDesignatedEmployee) "Vest funded accrued benefits or credited accounts. For profit sharing or stock bonus discontinuance use Treasury notice date.",
   instructionIf test "Apply immediate vesting through termination date.",
   db "Treat voluntary employee amounts as a separate defined contribution plan.",
   instructionIf (!allowed) "Reject prohibited amendment or forfeiture. Recognize §412(d)(2) and ERISA §4281 exceptions.",
   instructionIf (a.removesEarlyOrEarnedSubsidy || a.eliminatesOptionalForm) "Test pre-amendment service rights.",
   instructionIf a.removesEarlyOrEarnedSubsidy "Protect early benefit or retirement-type subsidy.",
   instructionIf a.eliminatesOptionalForm "Protect optional distribution forms subject to exemptions.",
   instructionIf true "Subsidy conditions may be met before or after amendment. Regulatory burden relief requires no more than de minimis harm. Separate relief may cover forms alone.",
   esop "Recognize qualified ESOP modifications.",
   esop "§409(a) tax credit plan included.",
   esop "§4975(e)(7) plan included.",
   esop "Nondiscriminatory distribution change alone permissible.",
   form "Apply direct-transfer exception only on all prescribed conditions.",
   transfer "Transferred account previously subject to those forms.",
   transfer "Both plans authorize.",
   transfer "Require voluntary election.",
   transfer "Advise of consequences before election.",
   instructionIf (!d && a.directDCTransferBothAuthorized && a.informedVoluntaryTransferWithSingleSum) "Voluntary informed transfer with single sum protected.",
   form "Include mergers, equivalent transfers and consolidation among employers.",
   instructionIf (!d && a.sameTimingAndAtLeastSameAccountInSingleSum) "Optional form may be removed subject to regulations.",
   form "Preserve single sum at same times.",
   form "Preserve at least same account share."]

def grandfatheredParticipationRows (q : OwnershipOfPension) : List Finding :=
  let v := q.vesting
  let e := q.exempt
  let special := !ordinaryParticipationTest e
  let early := !special && earlyServiceDateAvailable v
  let eligible := instructionIf early
  [instructionIf special "Pre-ERISA participation and vesting rules.",
   instructionIf (e == .publicBody) "Government plan exception.",
   instructionIf (e == .church false) "Nonelecting church exception.",
   instructionIf (e == .withoutEmployerMoneySince1974) "No employer contributions after September 2, 1974.",
   instructionIf (e == .fraternalOrVebaEmployeeFunded) "Employee-funded §501(c)(8) or (9) plan.",
   instructionIf (special && q.preERISATests) "Meets §401(a)(4) and (7) as effective September 1, 1974." ++ instructionIf (special && !q.preERISATests) "Pre-ERISA tests failed.",
   countIf early (planRetirementMonth v) ++ eligible "Service age alone preserves uniformity.",
   eligible "Both plan and individual must qualify.",
   eligible "Defined benefit term by December 8, 2014.",
   countIf early (min (12*v.planNormalAge) (max 780 (v.ageAtAdmissionInMonths+60))),
   countIf early v.statutoryServiceYears,
   eligible "A subset of employers or participants suffices.",
   eligible "Later expansion allowed subject to individual cut-off.",
   eligible "Limited to protected individuals.",
   instructionIf (early && v.participatesBy20170101) "Participant by January 1, 2017.",
   instructionIf (early && !v.participatesBy20170101 && v.employedByMaintainerBy20170101) "Later participant previously employed by maintainer by that date."]

def allMinimumVesting (q : OwnershipOfPension) :=
  List.flatten [whenPlanApplies (ordinaryParticipationTest q.exempt)
    (List.flatten [vestingAndCashRows q,pensionGrowthRows q,rightsAmendmentRows q]),
    grandfatheredParticipationRows q]

def pensionWithNewSchedule (putsChoiceInNotice : Bool) : OwnershipOfPension :=
  let v : IndividualPensionHistory :=
    ⟨protectedParent 1200,true,true,false,true,false,false,false,0,100,none,65,540,504,
      none,0,false,false,false,0,9800,false,false,false,true⟩
  let accrual : AccrualTests :=
    ⟨2400,12000,11000,12000,36,276,12000,[600,800],true,0,0,0,false,false,false,false,
      true,true,none,true,some 500,[],true,none,0,0,false⟩
  let rights : RightsAmendment :=
    ⟨true,100,putsChoiceInNotice,false,false,false,false,false,false,false,false,false,
      false,false,true,false,false⟩
  ⟨v,accrual,rights,.none,false,some 200,8000,900,0,100⟩

theorem protection_at_three_requires_schedule_choice :
    protectedVesting (pensionWithNewSchedule true).vesting = 100 ∧
    employeeVestingPasses (pensionWithNewSchedule true) = some true ∧
    employeeVestingPasses (pensionWithNewSchedule false) = some false := by decide +kernel

theorem later_rates_test_nonadjacent_years :
    worstLaterRate [300,400] ∧ worstLaterRate [330,401] ∧
    !worstLaterRate [300,330,401] := by decide +kernel
end TaxLaw.CorporateEarningsLaw
