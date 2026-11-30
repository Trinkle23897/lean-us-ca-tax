import TaxLaw.HousingAllocationCertificates

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open FinancingLaw

def sponsorCashAndLimits (next : Bool) (x : OwnerCreditYear) : List Finding :=
  let r := x.cash
  let c := retainOrRestrict r
  let yes := c.isSome
  let check := instructionIf true
  [check "Additional limits on distributions throughout the compliance period.",
   optionalAmount (c.map Prod.fst) ++ reviewIf (!yes) "Check compliance year and elected equity distribution.",
   amountIf yes (equityCash r),amountIf yes r.paidEquityExcludingUnpaidInvestorNotes,
   shareIf yes r.firstYearClosingAdjustedBasis 5,
   amountIf yes r.electedOtherCashUsingFloorSpaceOperatingCosts,
   amountIf (yes && r.complianceYear ≤ 15) r.accumulatedFromUnavailableFirstFiveDistributions,
   check "Apply aggregate return limit to partners or shareholders.",
   optionalAmount (c.map Prod.snd) ++ check "Use remainder to reduce restricted rents or expand restricted units.",
   check "Modify §42(f) period and basis rules.",countIf true 4,
   check "No §42(f)(2) first-year proration.",check "Modify basis increase rules.",
   optionalAmount ((housingComponents next x).map Prod.snd),
   check "Use modified §42(h) ceiling.",check "Replace §42(h)(2) with full-period rule.",
   amountIf true x.program.pool.allFourYearsOfAwardsThisYear,
   check "Omit §42(h)(3)–(5), (6)(E)(i)(II), (6)(F),(G),(I), (7) and (8)."]

def housingProgramRows (x : OwnerCreditYear) : List Finding :=
  let p := x.program.pool
  let y := p.calendarYear
  let fund := funding p
  let more := x.program.extra
  let ok := fund.isSome
  let updated := !earlierHousingProgram x
  let final := farmRelease (!updated) x.program.last
  let farms := (additionalFarm20 p).getD 0
  let score := instructionIf (y ≥ 2021)
  [shareIf ok (aggregateIndexed p) p.urbanCPI2001 ++ reviewIf (!fund.any (·.withinCombinedCeiling)) "Verify indexed and supplementary ceilings against all four years of awards.",
   shareIf ok (ordinaryPool p) p.urbanCPI2001,
   amountIf ok (fullSupplement p) ++ reviewIf (!(roundRules (!updated) x.program.annual).2.1) "Check 2021 waiting period, survey and alignment.",
   instructionIf (specialFunding more).1 "Eligible for increased allocation.",
   countIf (y == 2020 && (specialFunding more).1) more.canCommenceWithinDays,
   score "CTCAC and CDLAC score efficient use of subsidy and bonds.",
   score "Use unit sizes, count and density.",
   score "Assess proximity to jobs, amenities and transit.",
   score "Consider location.",
   score "Assess service to very and extremely low-income households.",
   score "Account for project costs and updated definitions.",
   instructionIf (y == 2021) "Emergency bond regulations allowed.",
   score "Consider maximum housing-need and five additional site-amenity points for farmworker housing.",
   instructionIf updated "Consider separate farmworker housing type and rural amenity scale.",
   optionalAmount (fund.map (·.mixedProgramUpperBound)),
   shareIf (ok && 2024 ≤ y && y ≤ 2034) farms 20,
   amountIf (ok && 2024 ≤ y && y ≤ 2034) final.2 ++ instructionIf ok (if updated then "Release balance after final round." else "Release balance before final round."),
   shareIf (ok && 2035 ≤ y) farms 20,
   instructionIf (more.cdlacCompetition && !more.dedicatedToMixedIncomeProgram) "Unsubsidized building allocations permitted in competitive year.",
   instructionIf (specialFunding more).2 "CTCAC sets reasonable construction start time.",
   instructionIf more.amountUnallocatedAfterLastCDLACRound "Remaining allocation available to qualifying unsubsidized buildings.",
   amountIf ok p.stillUnusedPriorYears,
   amountIf ok p.returnedBecauseUntimelyOrByMutualCancellation,
   amountIf ok 500000,
   amountIf ok p.unallocatedOrReturnedFromFormerFarmworkerCredits,
   amountIf final.1 0 ++ instructionIf final.1 "No assistance for required H-2A housing.",
   countIf true 30]

def housingRemediesAndPriorities (corp : Bool) (x : OwnerCreditYear) : List Finding :=
  let a := x.remedies.agreement
  let r := regulate x.remedies
  let s := x.priority.atFiling
  let p := {x.priority with atRiskOfConversion := convertible x.conversion}
  let ok := atApplication s
  let rank := ok && !p.extraCreditG1B
  let y := x.program.annual
  let score := fun (q : Bool) => instructionIf (rank && q) "Use statutory priority criterion."
  let check := instructionIf true
  let agreement := instructionIf a.committeeAndSponsorSubordinateWhereRequired "Recorded sponsor agreement. Subordinate to designated institutional liens."
  let exempt := check "Disregard §42(j) federal recapture."
  let rural := ruralRound x.program.rural
  let tie := corp && x.program.tied
  List.flatten [
    if corp then [exempt,agreement] else [exempt ++ agreement],
    [countIf (a.termYears ≥ 30) a.termYears,
   instructionIf a.recordedInProjectCounty "Recorded in county of project.",
   instructionIf a.identifiesStateAndLocalEnforcers "Identify enforcing agencies.",
   instructionIf (r.any (·.enforceInStateCourt)) "Third-party enforcement in state court.",
   instructionIf a.beneficiaryRightsAndModified42Included "Incorporate modified §42.",
   instructionIf (r.any (·.sponsorMustNotifyCommitteeOrDesignee)) "Notify CTCAC of IRS nonqualification.",
   instructionIf (r.any (·.sponsorExpressRightToKeepRents)) "Assigned rents retained until default.",
   instructionIf (r.any (·.rentCollectionPossessionSpecificPerformanceReceiverOrOtherRelief)) "Rent collection, possession, receiver, specific performance or other appropriate relief.",
   countIf (y.deadlinesPeriodCapsAndAllocationDatesSet && (y.annualApplicationPeriods ≥ 2 || y.lawRuleOrSimilarEventPreventsTwo)) y.annualApplicationPeriods,
   instructionIf y.qualifiedPlanFollowing42m1BC "Use qualified plan under §42(m)(1).",
   check "Additional state threshold and preference rules.",
   instructionIf ok "All threshold requirements satisfied at application.",
   instructionIf s.regionalNeedAndDemand "Need and demand demonstrated.",
   instructionIf s.sufficientFinanceAndExtendedOperations "Finance sufficient through extended use.",
   ratioIf (s.totalEstimatedFinancing > 0) s.enforceableCommitment s.totalEstimatedFinancing,
   instructionIf s.siteControlMaintained "Site control maintained.",
   instructionIf s.zoningCompliance "Local use and zoning satisfied.",
   instructionIf s.teamExperienceAndCapacity "Team experience and financial capacity.",
   instructionIf s.feasibilityDemonstratedIncludingDevelopmentFeeLimit "Feasibility and capped development fee.",
   score (p.affordableToLowestIncomes && p.longestCommitment),
   score p.affordableToLowestIncomes,
   score p.longestCommitment,
   instructionIf rank "Use supplemental preferences.",
   score p.substantialQualifiedUnitsWithThreeBedroomsForLargeFamilies,
   score p.singleRoomForVeryLow,
   score p.atRiskOfConversion,
   score (p.costs > 0 && (20*p.publicLongTermSupport ≥ 3*p.costs || 10*p.equity ≥ 3*p.costs)),
   score p.uncommonAmenities,
   instructionIf p.extraCreditG1B "Omit both sets of preferences.",
   check (if tie then "Submission date allowed to break equal rating." else "Do not prefer earlier submission.")],
    if corp then [amountIf rural.1 x.program.rural.reserved ++ amountIf true rural.2 ++
      reviewIf (!rural.1) "Rural reserve must reach one fifth."] else []
  ]
end TaxLaw.CorporateEarningsLaw
