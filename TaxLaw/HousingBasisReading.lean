import TaxLaw.HousingBasisReduction

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

def housingDay (b : Bool) (d : Date) := clause b (d.valid = false) (CreditEffect.date d)

def housingPercentageRows (q : DwellingClaim) : CreditRows :=
  let x := q.property
  let v := creditToOwner q
  let ok := v.isSome
  let bp := approvedPercentage x
  let e := x.election
  let timely := e.any (earlierRateElection · x.bonds)
  let c := x.buildings
  let high := presentValue70 c x.bonds
  let floor := percentageFloor c x.bonds x.service x.agency.post2020NonMinimal
  let r := currentRoster x
  let o := unitMeasures x.policy r.units
  let measured := Incentives.measured o
  let raw := DRD.ratio (closeFraction x r) 10000 (eligibleHousingBasis c x.bonds)
  let services := x.policy.transitionalHomelessProject24Months
  let project := projectComplies x
  [[money ok ((v.map (·.taxpayerCredit)).getD 0),requireReview (!ok) "Check service dates, full months, awards and credit period"],
   [rateWhen ok bp],
   [money ok ((v.map (·.closingQualified)).getD 0)],
   [note true "Applicable percentage for this building"],
   [housingDay ok (rateSelection x.service e),note ok "Use the prescribed rate for this month"],
   [housingDay true x.service],
   [note e.isSome "Earlier month election"],
   [note (timely && e.any (·.bindingAllocationAgreement)) "Agreement binding the agency, owner and successors"],
   [note (timely && e.any (·.bondIssue) && halfFinanced x.bonds) "Month of §42(h)(4)(B) issue"],
   [note timely "Irrevocable election by fifth day after month",requireReview (e.isSome && !timely) "Verify election dates and binding event"],
   [rateWhen true x.publishedApplicableBP,note true "Prescribed ten-year present-value percentage"],
   [rateWhen high 7000],
   [rateWhen (!high) 3000],
   [note true "Use prescribed present-value assumptions"],
   [countWhen true (startHousingPeriod x),note true "Value at first year end"],
   [note true "Discount at 72% of mean annual federal mid- and long-term rates for the month"],
   [note true "Assume receipt on each year-end"],
   [note high "New unsubsidized property"],
   [note (x.service.stamp > 20080730) "After July 30, 2008"],
   [note (!x.bonds.remaining103Financing) "No counted federal subsidy"],
   [rateWhen (floor == 900) 900],
   [rateWhen (floor == 400) 400,note (floor == 400) "Requires qualifying post-2020 allocation or bond issue"],
   [note (housingWork c.category).isSome "Qualifying rehabilitation is a separate new building"],
   [note x.growthHistory.isSome "Apply §42(f)(3) to qualified basis growth"],
   [rateWhen true x.agency.allowablePercentage,money true x.agency.qualifiedBasisCap],
   [note true "Qualified basis by building"],
   [money ok ((v.map (·.closingQualified)).getD 0)],
   [rateWhen measured (closeFraction x r)],
   [money (ok && originalBuildingOK x) (eligibleHousingBasis c x.bonds)],
   [rateWhen measured (Incentives.fractionBP o),note measured "Apply the smaller fraction"],
   [rateWhen measured (DRD.ratio 10000 o.allUnits o.qualifyingUnits)],
   [countWhen measured o.qualifyingUnits],
   [countWhen measured o.allUnits],
   [rateWhen measured (DRD.ratio 10000 o.allResidentialSpace o.qualifyingSpace)],
   [countWhen measured o.qualifyingSpace],
   [countWhen measured o.allResidentialSpace],
   [money services (servicesAdd x.policy c raw)],
   [money services c.transitionalServiceBasis],
   [fractional services raw 5],
   [note project "Qualified low-income building"],
   [note project "Continuous qualified project participation during compliance"],
   [housingDay project x.extended.starts],
   [countWhen project (startHousingPeriod x+14)],
   [note project "Tax Reform Act of 1986 §201(a) applies"]]

def acquiredBasisRows (x : AffordableProperty) : CreditRows :=
  let c := x.buildings
  let a := housingPurchase c.category
  let old := a.isSome
  let allowed := originalBuildingOK x
  let uses := (a.map (·.priorUses)).getD []
  let skip := fun (k : EarlierHousingUse) => uses.any (fun p => p.1 == k)
  let ps := c.premiumUnits
  let premium := !ps.isEmpty
  let facility := c.censusTractDesignation && c.communityFacilityFor60Percent > 0
  let basis := c.projectEligibleBasisForFacilities
  let boost := housingBoost c x.bonds
  let rehab := (housingWork c.category).isSome
  let assigned := x.holding.successorPurchased.isSome
  [[note true "Compute first-year eligible basis"],
   [money (!old && allowed) (unboostedHousing c x.bonds)],
   [note old "Existing building"],
   [money (old && allowed) (eligibleHousingBasis c x.bonds)],
   [money (old && !allowed) 0],
   [note (old && allowed) "Meets acquisition criteria"],
   [note (a.any (·.purchased179)) "§179(d)(2) purchase"],
   [note (a.any elapsedTen) "At least ten years after last counted placement"],
   [note (a.any (·.previousRelatedUse)) "Prior taxpayer or related service disqualifies"],
   [note (a.any (·.regularRehabilitationQualified)) "Separate rehabilitation credit allowed"],
   [money old c.otherPropertyBasisRolledIn,note old "Remove basis traced to other property"],
   [note old "Disregard enumerated placements"],
   [note (skip .transferredBasis) "Transferred basis from prior owner"],
   [note (skip .inherited) "Inherited basis under §1014(a)"],
   [note (skip .publicTaxExempt) "Prior ten-year test met with exempt government or nonprofit income"],
   [note (skip .purchaseMoneyForeclosureResoldWithinYear) "Purchase-money foreclosure, prior ten-year test and resale within twelve months"],
   [note (skip .singleFamilyPrincipal) "Single-family residence solely used as owner's principal home"],
   [note old "Test relationships under §§267(b), 707(b)(1) and 52"],
   [money premium (ps.map removePremium).sum,note premium "Exclude superior non-low-income unit basis"],
   [note premium "Limited election for quality premium"],
   [countWhen premium (ps.filter smallExcess).length],
   [countWhen premium (ps.filter (fun p => p.excludeOnlyPremium && smallExcess p)).length],
   [money premium (ps.map premiumExcess).sum],
   [money premium (ps.map PremiumDwelling.cost).sum],
   [money premium (ps.map PremiumDwelling.costAtAverageLowIncomeQuality).sum],
   [note premium "Use average cost per square foot unless another measure is prescribed"],
   [note true "Residential basis and limited additions"],
   [money true c.firstCloseResidential],
   [money true c.commonFacilities,note true "Depreciable common areas and comparable amenities"],
   [money facility (facilityBasis c)],
   [money facility (facilityLimit basis)],
   [fractional facility (min 15000000 basis) 4],
   [fractional facility (basis-15000000) 10],
   [money facility c.facilityAllowanceUsedElsewhere,note facility "Share one limit across community facilities"],
   [note facility "Primarily serves residents at or below 60% of area median income"],
   [note true "Ignore §1016(a)(2) and (3) adjustments"],
   [money true (c.grantFirstYear+c.postFirstYearGrantCosts),note true "Remove costs financed by federal grants"],
   [note boost "Qualifying area or feasibility designation"],
   [rateWhen (boost && !rehab) 13000],
   [rateWhen (boost && rehab) 13000],
   [note c.censusTractDesignation "HUD tract or district. At least half of households below 60% AMI or poverty rate at least 25%"],
   [note c.censusTractDesignation "20% population limit within each statistical area"],
   [note c.censusTractDesignation "Group all nonmetropolitan areas of each state"],
   [note c.difficultDevelopmentDesignation "HUD high construction, land and utility costs relative to median"],
   [note c.difficultDevelopmentDesignation "Aggregate 20% population limits for metropolitan and nonmetropolitan areas"],
   [note boost "Definitions for geographic designation"],
   [note boost "Most recent available decennial census"],
   [note boost "Area income under §42(g)(4)"],
   [note boost "Metropolitan area under §143(k)(2)(B)"],
   [note boost "County or portion outside a metropolitan area"],
   [note (c.stateFeasibilityBoost && !anyBondRelief x.bonds) "State feasibility determination authorizes difficult-area treatment",
    note (c.stateFeasibilityBoost && anyBondRelief x.bonds) "Bond relief bars the state designation override"],
   [note (a.any (fun y => y.federallyAssisted || y.stateAssisted)) "Assistance removes the ten-year requirement"],
   [note (a.any (·.bankFailureWaiver)) "Approved waiver for acquisition from defaulted institution, receiver or conservator"],
   [note old "Check substantial housing assistance, financing or operation"],
   [note (a.any (·.federallyAssisted)) "Eligible HUD or USDA housing program"],
   [note (a.any (·.stateAssisted)) "Comparable state program"],
   [note assigned "Acquisition during predecessor's compliance period"],
   [note assigned "No fresh §42(d)(2)(B) test"],
   [note assigned "Continue prior owner's amount for the remaining period"],
   [note assigned "Qualifying transfer of credited property"],
   [note assigned "Prior owner received §42 credit"],
   [housingDay assigned (x.holding.successorPurchased.getD x.service)]]

def rehabilitationAndTimingRows (q : DwellingClaim) : CreditRows :=
  let x := q.property
  let a := housingPurchase x.buildings.category
  let r := housingWork x.buildings.category
  let rehab := r.isSome
  let h := r.getD housingRehab2025
  let per := perUnitMinimum x.service h
  let allowed := rehab && originalBuildingOK x
  let v := creditToOwner q
  let n := housingPeriod x
  let valid := v.isSome
  let cost := basisAtClose x x.firstClose
  let first := startHousingPeriod x
  let extra := (v.map (·.adjustedAddedBasis)).getD 0
  let waived := a.any waivedAcquisitionRehab
  [[note allowed "Separate new building for rehabilitation"],
   [note rehab "Determine eligible capital cost"],
   [money rehab h.capitalExpenditures24Months],
   [note rehab "Exclude acquisition and §42(d)(3)–(4) disallowed costs"],
   [note allowed "Thresholds and low-income benefit met"],
   [note (rehab && h.qualifiesLowIncomeBenefit) "Allocated to or substantially benefits low-income units"],
   [countWhen rehab 24,note rehab "Meet both expenditure tests unless waived"],
   [fractional (rehab && !h.governmentAcquisitionElection) h.adjustedBasisAtStart 5],
   [money rehab (per*(restrictedUnits x.policy x.firstClose.units).length)],
   [note (rehab && h.governmentAcquisitionElection) "Government acquisition election waives 20% test and uses 30% present value class"],
   [countWhen rehab first,note rehab "Test at first year end"],
   [money (rehab && x.service.year > 2009) per],
   [money rehab 6000,note rehab "Statutory amount before adjustment"],
   [countWhen rehab 2008,note rehab "Index to service year under §1(f)(3)"],
   [money rehab per,note rehab "Nearest $100"],
   [note rehab "Rules for the separate building"],
   [housingDay allowed x.service,note allowed "End of selected 24-month period"],
   [rateWhen allowed (closeFraction x x.firstClose)],
   [note rehab "Acquisition failure alone does not bar separate work"],
   [note rehab "Claim rehabilitation once under separate new or existing building treatment"],
   [note rehab "Verify regulations for a group of units"],
   [countWhen valid n,note valid "Ten credit years within fifteen compliance years"],
   [countWhen (!x.nextYearElection) first],
   [countWhen x.nextYearElection first],
   [note (projectPasses x.policy x.firstClose) "Meets first year-end test. Deferral election irrevocable"],
   [rateWhen valid (openingFraction x)],
   [countWhen valid (x.fullMonthsAtFirst.map (housingFraction x.policy)).sum,note valid "Sum monthly closing fractions in basis points"],
   [countWhen valid 12],
   [money valid (deferredHousing x),note valid "First-year reduction deferred to year eleven"],
   [note (valid && n > 1) "Measure expansion against original closing basis"],
   [money (valid && n > 1) ((v.map (·.closingQualified)).getD 0)],
   [money valid cost],
   [fractional (valid && extra > 0) (2*extra*approvedPercentage x) 30000],
   [money (valid && extra > 0) extra,note (valid && extra > 0) "Prorate new increase by months"],
   [countWhen valid x.holding.qualifyingDays,money valid ((v.map (·.taxpayerCredit)).getD 0)],
   [countWhen a.isSome first,note a.isSome "Start no earlier than rehabilitation credit period"],
   [note waived "Special waiver for existing building"],
   [note waived "Regular rehabilitation qualification waived for acquisition"],
   [countWhen waived first],
   [note waived "Both relaxed conditions met"],
   [note (a.any (·.bankFailureWaiver)) "Approved bank-failure waiver"],
   [note waived "Ignore 20% test. Require two-thirds of per-unit minimum for acquisition only"]]

end TaxLaw.BusinessCreditsLaw
