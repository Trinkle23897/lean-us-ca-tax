import TaxLaw.CoverageOfKeyParticipants

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open RetirementLaw

def protectionsInKeyPlan (q : KeyEmployeeGroup) : List Finding :=
  let heavy := statusAtDetermination q
  let on := heavy == some true && !q.goodFaithCollectiveUnit
  let minimum := minimumSpecialAccrual q
  let nonkey := on && employeeIsKey q == some false
  let life := nonkey && q.definedBenefit
  let basic := nonkey && !q.definedBenefit
  let years := q.serviceInHeavyYearsWithCurrentOrFormerKeySince1984
  let vert := keyPlanProtection q
  let b := instructionIf life
  let rule := instructionIf on
  let keyDB := keyValueTotal q (fun z => z.key && z.definedBenefit)
  let keyDC := keyValueTotal q (fun z => z.key && !z.definedBenefit)
  let total := keyValueTotal q (fun _ => true)
  let held := heavy.isSome
  let test := instructionIf held
  let who := q.individual
  let officerLimit := if who.year == 2025 then 230000 else 220000
  let owners := !q.employerIsGovernment
  let five := owners && who.highestOwnershipBP > 500
  let one := owners && who.highestOwnershipBP > 100
  let distribution := fun (f : EmployeeAssetValue → Nat) => amountIf held
    (((q.entries.filter (fun z => !z.formerKeyOnly && z.servicesInLastYear)).map f).sum)
  let inert := instructionIf true "Former subsection has no operative rule."
  [instructionIf (specialBenefitPassed q == some false) "Participant fails a top-heavy qualification requirement." ++ reviewIf (specialBenefitPassed q).isNone "Verify plan grouping, lookbacks, nonduplication and officer rank.",
   ratioIf on vert 10000,
   optionalAmount minimum,
   rule "Either accelerated vesting schedule.",
   ratioIf (on && q.cliff) vert 10000,
   ratioIf (on && !q.cliff) vert 10000,
   rule "Retain consistent §411 rules.",
   optionalAmount (minimum.filter (fun _ => life)),
   ratioIf life (requiredHeavyPercentage q) 100,
   ratioIf life (2*years) 100,
   ratioIf life 20 100,
   countIf life years,
   b "Start with §411(a) years.",
   b "Exclude disallowed service.",
   b "Omit years without top-heavy plan year ending therein.",
   b "Omit pre-1984 plan years.",
   b "Disregard service when no current or former key benefited.",
   shareIf life q.testedCompensation.sum q.testedCompensation.length,
   countIf life q.testedCompensation.length ++ b "Highest aggregate over up to five consecutive years.",
   b "Adjust for years outside the service years.",
   b "Unless plan otherwise provides, restrict test window.",
   b "Exclude years ending in pre-1984 plan years.",
   b "Exclude years beginning after last heavy year.",
   b "Single life at normal retirement without ancillary benefits.",
   optionalAmount (minimum.filter (fun _ => basic)) ++ instructionIf basic "Include employer match toward 3%.",
   ratioIf (basic && !q.underpinsGroupDB) (min 300 q.highestContributionRateBP) 10000,
   instructionIf basic "Aggregate required defined contribution plans.",
   ratioIf (basic && q.underpinsGroupDB) 3 100,
   instructionIf (basic && q.individualUnderServiceOrAgeExcluded) "Minimum contribution test may exclude employees below ordinary §410(a)(1) minima.",
   inert,
   rule "Disregard public Social Security contributions and benefits.",
   rule "Coordinate plan minima without gaps or duplication.",
   test "Determine top-heavy status.",
   instructionIf (heavy == some true) "Top-heavy plan.",
   amountIf held keyDB,
   amountIf held keyDC,
   test "Required group members share group status.",
   test "Test combined holdings.",
   test "Apply mandatory and elective aggregation.",
   test "Include plans with key participants.",
   test "Include plans enabling those plans to satisfy §401(a)(4) or §410.",
   test "May add plans where expanded group still meets both rules.",
   instructionIf (heavy == some true) "Aggregation result meets strict excess test.",
   amountIf held (keyDB+keyDC),
   amountIf held keyDB,
   amountIf held keyDC,
   ratioIf held (keyDB+keyDC) total,
   test "Adjust for prior distributions.",
   test "Add to accrued benefit values.",
   test "Add to account balances.",
   distribution (·.distributionsLastYearAllReasons) ++ test "Include terminated required plans.",
   distribution (·.earlierFourYearsOtherReasons) ++ test "Five years except severance, death or disability.",
   test "Apply valuation exclusions.",
   distribution (·.ineligibleEmployeeRollover) ++ test "Disregard specified employee-initiated post-1983 inbound amounts absent regulatory relief.",
   countIf held (q.entries.filter (·.formerKeyOnly)).length,
   dateIf held q.endOfFirstOrPriorYear,
   dateIf (!q.planIsFirstYear) q.endOfFirstOrPriorYear,
   dateIf q.planIsFirstYear q.endOfFirstOrPriorYear,
   test "Regulatory alternative year period permitted.",
   countIf held (q.entries.filter (fun v => !v.servicesInLastYear)).length,
   test "Non-key accrual valuation.",
   test "Use employer-wide accrual method.",
   test "Otherwise use slowest §411(b)(1)(C) accrual.",
   instructionIf q.simplePlan "Exclude SIMPLE retirement account.",
   instructionIf (q.safeHarborOnly || q.starterDeferralsOnly) "Exempt arrangement only.",
   instructionIf q.safeHarborOnly "Qualifying §401(k) and matching safe harbor.",
   instructionIf q.starterDeferralsOnly "Starter or §403(b) deferral-only plan.",
   test "Omitting long-term part-time employer contributions alone preserves exemption. May credit contributions against other heavy plans in group.",
   inert,
   test "Apply employee definitions.",
   instructionIf (employeeIsKey q == some true) "Key employee.",
   amountIf (owners && who.includedOfficerWithinLimit && who.compensation > officerLimit) officerLimit,
   ratioIf five who.highestOwnershipBP 10000,
   amountIf (one && who.compensation > 150000) who.compensation,
   countIf owners (officerCountCeiling q.includedHeadcount) ++ instructionIf q.employerIsGovernment "No governmental key employees.",
   instructionIf five "More than 5% ownership.",
   test "For corporation, outstanding stock value or voting power after attribution.",
   test "For noncorporation, capital or profits.",
   ratioIf one who.highestOwnershipBP 10000,
   test "Apply ownership modifications.",
   test "Substitute 5% in §318(a)(2)(C).",
   test "Apply corresponding noncorporate ownership rules.",
   test "Do not aggregate under §414(b),(c),(m) in testing ownership.",
   amountIf owners who.compensation,
   instructionIf (employeeIsKey q == some false) "Non-key.",
   test "Include §401(c)(1) self-employed individuals.",
   test "Treat them as employees.",
   test "Use §401(c)(2) earned income as compensation.",
   instructionIf q.goodFaithCollectiveUnit "Minimum and vesting tests excepted for covered employee.",
   test "Include beneficiaries.",
   test "Treat SEP as defined contribution.",
   distribution (fun v => v.electedSEPContributionsInstead.getD 0) ++ test "Election substitutes aggregate employer SEP contributions for employee balances."]
end TaxLaw.CorporateEarningsLaw
