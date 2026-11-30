import TaxLaw.HousingAwardReading

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def recaptureHousingRows (x : DwellingClaim) : CreditRows :=
  let h := x.property
  let active := x.recapture.isSome
  let q := x.recapture.getD housingDrop
  let n := housingPeriod h
  let compliant := projectComplies h
  let r := taxForHousingLoss q compliant n
  let ok := active && r.isSome
  let a := r.getD ⟨0,0,0,0⟩
  let drop := ok && reductionSubjectTo42 q compliant > 0
  let large := active && largeHousingPartnership q
  let notice := q.lateDeficiencyNotice
  let afterSale := drop && notice.any (·.valid)
  [[note drop "Loss of qualifying basis",requireReview (active && !ok) "Recompute prior credits, uses, carryovers and interest"],
   [money active q.currentBasisUsed],
   [money active q.previousBasisUsed],
   [money drop (a.taxable+a.interest),note drop "Increase chapter 1 tax"],
   [money drop (a.taxable+a.interest)],
   [money drop a.taxable],
   [money drop a.interest,note drop "§6621 overpayment interest separately from prior due dates"],
   [money drop a.interest,note drop "Interest deduction barred"],
   [money drop a.accelerated],
   [money drop q.originalCreditsBeforeLimit],
   [countWhen drop (acceleratedFifteenths n),note drop "Rate in fifteenths relative to level credits over fifteen years"],
   [money (drop && !large) a.unusedAdjustment,note (drop && !large) "Adjust unused carrybacks and forwards instead of taxing them"],
   [money active q.previousBasisUsed,note active "Only previously counted basis"],
   [money active q.previousAdditional,note active "Charge basis loss to later additions first"],
   [note drop "Exclude tax increase from other credit limits"],
   [money active q.restoredCasualty,note active "Except casualty loss restored within a reasonable time"],
   [note (active && q.deMinimisFloorWaiverWhileQualified && compliant) "Authorized fraction waiver"],
   [note (active && q.deMinimisFloorWaiverWhileQualified) "De minimis floor space change"],
   [note (active && compliant) "Remains a qualified building"],
   [note large "Special partnership rules"],
   [note large "Partnership treated as taxpayer"],
   [money large q.originalCreditsBeforeLimit,note large "Credit deemed allowed to partnership"],
   [note large "Do not limit recapture to actual uses"],
   [money (large && ok) (a.taxable+a.interest),note large "Allocate tax increase by current taxable income shares"],
   [countWhen active q.partnerCountAfterSpousesCombined,note large "At least 35 partners without election out"],
   [note active "Combine spouses and estates for the count"],
   [note (active && q.irrevocablyElectedOut) "Irrevocable election out"],
   [note (active && q.soldInterest && q.expectsQualifiedRemainingUse) "Disposition alone avoids recapture where qualified use reasonably expected"],
   [note afterSale "Disposition followed by basis loss"],
   [housingDay afterSale (ISO.afterMonths (notice.getD h.service) 36),note afterSale "Earliest assessment bar after notice"],
   [note afterSale "Three-year period supersedes an earlier bar"]]

def housingDebtRows (x : DwellingClaim) : CreditRows :=
  let h := x.property
  let first := startHousingPeriod h
  let allowed := eligibleHousingBasis h.buildings h.bonds
  let q := x.nonprofitLoan
  let any := fun (f : SubsidizedDebt → Bool) => q.any f
  let eligible := any (fun l => eligibleNonprofitDebt l first allowed)
  let below := eligible && any discountedLoan
  let late := any (fun l => lenderFactsKnown l first && deficiencyUnderK l first)
  let due := fun (f : SubsidizedDebt → California.Date) =>
    housingDay q.isSome ((q.map f).getD h.service)
  let principal := (q.map (fun l => netAllowanceChange l.prior)).getD 0
  let interest := (q.map (·.underpaymentInterest)).getD 0
  [[note true "At-risk financing basis adjustments"],
   [note true "Apply §49(a)(1), (2) and (b)(1) except §49(a)(1)(D)(ii)(II) and (iv)(I)"],
   [note q.isSome "Special nonprofit financing"],
   [note eligible "Qualifying nonprofit loan exception",requireReview (q.isSome && !eligible) "Apply usual financing and liability tests"],
   [note eligible "Disregard active and regular lending requirement"],
   [note eligible "Disregard §49(a)(1)(D)(iv)(II) test"],
   [note (any securedHousingLoan) "Secured by building or qualifies for federal assistance exception"],
   [note (any (·.federalAgencyForbidsSecurityAndAssists)) "Federal mortgage agency prohibits a security interest in assisted building"],
   [note (any (·.proceedsAcquireOrImprove)) "Loan proceeds acquire or improve property"],
   [rateWhen q.isSome 6000,note (any (fun l => nonprofitBasisTest l allowed)) "Net wraparound debt within eligible basis cap"],
   [due (fun l => repaymentDeadline l first),note q.isSome "Full repayment deadline"],
   [due SubsidizedDebt.maturity],
   [due (fun l => lastRepaymentWindow l first)],
   [housingDay (any (·.refinancedOrSold.isSome)) ((q.bind SubsidizedDebt.refinancedOrSold).getD h.service)],
   [note (any (fun l => !l.lenderDescribed49D4ii)) "90 days from earlier of loss of qualification or fifteen years past compliance"],
   [money below ((q.map (·.attributableValueAtAFR)).getD 0),note below "Use present value at AFR for affected basis where net rate more than one point below AFR"],
   [money late (principal+interest),note late "Assess repayment failure in its own tax year"],
   [note late "Interest starts with due date of first eligible return"],
   [note late "Interest ends on due date of default-year return"],
   [money late interest,note late "Apply §6621 underpayment rate and method"],
   [money late principal,note late "Recompute prior §38 allowances without defaulted financing"],
   [money late ((q.map (·.unusedAdjustment)).getD 0),note late "Revise unused lots and exclude tax increase from other credit limits"]]

def allocationAdministrationRows (x : AffordableProperty) : CreditRows :=
  let a := x.agency
  let u := a.inspections
  let c := x.administration
  let owners := c.firstYearCertificateOrException
  let reportOK := c.timelyAnnualReturn
  let agencyOK := c.timelyAnnualAgencyReport
  let planOK := allocationPlanOK u
  let checked := u.localCommentsMarketStudyAndPublicReasons
  let complete := u.preferencesAndComplianceMonitoring
  let consideration := fun (v : QAPCriterion) (s : String) => [note (u.criteria.contains v) s]
  let feasible := u.feasibilityAllThreeDatesAndSubsidyCertification
  let award := allocationThrough a x.service.year 2025 (housingPurchase x.buildings.category).isSome
  [[note owners "Initial building certification following first year-end"],
   [housingDay owners x.service],
   [money owners x.buildings.firstCloseResidential,money owners (eligibleHousingBasis x.buildings x.bonds)],
   [rateWhen owners a.allowablePercentage,money owners a.qualifiedBasisCap],
   [note owners "Identify irrevocable project set-aside election"],
   [note owners "Include prescribed supporting information"],
   [note (!owners) "No credit before late certification absent reasonable cause and lack of willful neglect"],
   [note reportOK "File annual information return as required"],
   [money reportOK (basisAtClose x (currentRoster x))],
   [rateWhen reportOK a.allowablePercentage,money reportOK a.qualifiedBasisCap],
   [note reportOK "Include additional required data"],
   [requireReview (!reportOK) "§6652(j) late return penalty"],
   [note agencyOK "Agency annual allocation report"],
   [money agencyOK (((a.awards.filter (·.allocatedIn == 2025)).map agencyCharge).sum)],
   [note agencyOK "Identify owner and building"],
   [note agencyOK "Include required supporting information"],
   [requireReview (!agencyOK) "§6652(j) late report penalty"],
   [money true award,note (!planOK) "No allocation without statutory procedures"],
   [note u.sameJurisdictionAndApprovedPlan "Plan approved under modified §147(f)(2) rules"],
   [note checked "Notify local executive and allow comment"],
   [note checked "Prior market study paid by developer and prepared by agency-approved disinterested party"],
   [note checked "Public written explanation for departures from priorities"],
   [note planOK "Qualified allocation plan"],
   [note planOK "Local selection criteria"],
   [note complete "Mandatory preferences"],
   [note complete "Lowest-income residents"],
   [note complete "Longest qualifying terms"],
   [note complete "Qualified tracts with concerted revitalization"],
   [note complete "Monitor compliance including habitability visits and notify IRS"],
   [countWhen true (u.criteria.eraseDups.length),note planOK "All statutory criteria covered"],
   consideration .location "Project location",
   consideration .housingNeeds "Housing needs",
   consideration .development "Development including existing housing revitalization",
   consideration .sponsor "Sponsor characteristics",
   consideration .specialNeeds "Special needs residents",
   consideration .waitingList "Public housing waiting lists",
   consideration .families "Tenants with children",
   consideration .eventualOwnership "Eventual tenant ownership",
   consideration .energyEfficiency "Energy efficiency",
   consideration .historicNature "Historic nature",
   [note (anyBondRelief x.bonds) "Bond project meets area plan requirements"],
   [money feasible a.feasibleLimitAndAgreement],
   [note feasible "Required feasibility factors"],
   [note feasible "Financing, sources and uses"],
   [note feasible "Expected tax benefit receipts"],
   [note feasible "Share used for project outside intermediary costs"],
   [note feasible "Reasonableness of development and operating costs"],
   [note feasible "Avoid impeding hard-to-develop areas. Determination carries no warranty"],
   [countWhen feasible 3],
   [note feasible "Application"],
   [note feasible "Allocation"],
   [housingDay feasible x.service],
   [note feasible "Certify all expected and applicable government subsidies before each determination"],
   [note x.bonds.issuerAndQualifiedPlan "Bond issuer makes required feasibility determination"],
   [note true "Apply implementing regulations"],
   [note true "Regulations cover project scope"],
   [note true "Multiple buildings and partial buildings"],
   [note true "Service in portions"],
   [note true "Annual computation assumes a full tax year"],
   [note true "Apply anti-avoidance rules"],
   [note true "Agency correction of administrative errors and omissions within a reasonable period"]]

end TaxLaw.BusinessCreditsLaw
