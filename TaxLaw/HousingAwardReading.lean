import TaxLaw.DwellingEligibilityReading

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def housingAllocationRows (x : AffordableProperty) : CreditRows :=
  let a := x.agency
  let xs := a.awards
  let old := (housingPurchase x.buildings.category).isSome
  let amount := allocationThrough a x.service.year 2025 old
  let current := !xs.isEmpty
  let applied := xs.filter (fun q => thisHousingAward q x.service.year 2025 old > 0)
  let any := fun (f : HousingAwardType → Bool) => applied.any (fun q => f q.method)
  let increase := any (fun q => match q with | .additional .. => true | _ => false)
  let carry := any (fun q => match q with | .carryover .. => true | _ => false)
  let project := any (fun q => match q with | .projectWide .. => true | _ => false)
  let budget := a.stateBudget2025
  let ok := budget.any budgetVerified
  let cash := fun (f : HousingBudget → Nat) => money ok ((budget.map f).getD 0)
  let cities := budget.any (fun q => !q.homeRulePopulations.isEmpty)
  let b := x.bonds
  let exempt := anyBondRelief b
  let n := a.nonprofit
  let nonprofit := n.any nonprofitQualified
  [[money current amount,note current "Limit annual credit to allocation subject to bond rules"],
   [countWhen current applied.length,note current "Ordinary award by service year-end"],
   [note (any (fun q => match q with | .laterBinding .. => true | _ => false)) "Timely binding commitment for specified later year"],
   [note increase "Additional award by the end of its first applicable year"],
   [note increase "Limited to allowable credit on additional qualified basis"],
   [note increase "Measure at first year of this award"],
   [note increase "Compare prior award's initial closing basis"],
   [note increase "Charge full award for allocation purposes"],
   [note carry "Place in service by end of second following year"],
   [note carry "One-year project basis strictly above 10% of expected basis. Existing building also requires timely rehabilitation"],
   [note project "Multibuilding allocation"],
   [note project "Award during the project period"],
   [note project "Service in or after award year"],
   [note project "Building amount specified by service year-end"],
   [note project "Measure project period by calendar year"],
   [note project "Start with first possible award year for first building"],
   [note project "End with last building service year"],
   [money current amount],
   [note current "Apply throughout remaining compliance years ending in or after allocation year"],
   [money current (((xs.filter (·.allocatedIn == 2025)).map agencyCharge).sum),
    note current "Charge ceiling in award year only"],
   [cash otherHousingAgencies,requireReview (budget.isSome && !ok) "Verify state ceiling, award order and nonprofit reservation"],
   [note ok "Use state agency share. Divide among agencies under state rules"],
   [cash housingCeiling],
   [cash HousingBudget.previousUnused],
   [cash (fun q => indexedStateBase q.statePopulation)],
   [cash (fun q => 3*q.statePopulation)],
   [money ok 3455000],
   [cash HousingBudget.returnedFromPriorYears],
   [cash nationalToState],
   [cash nextStateCarry,note ok "Use old carry first on Form 8610. Returns include failed qualification, late basis test or mutual cancellation"],
   [cash assignedToPool,note ok "Assign unused old component to next national pool"],
   [cash assignedToPool],
   [cash HousingBudget.previousUnused],
   [cash HousingBudget.awardedStatewide],
   [cash nationalToState,note ok "Population-weighted share among qualified states"],
   [note (budget.any qualifyNational) "Qualified for national pool"],
   [note (budget.any (·.previousUnused == 0)) "Required to have allocated entire prior ceiling"],
   [note (budget.any qualifyNational) "Request by May 1"],
   [note cities "Constitutional home rule allocation"],
   [cash (fun s => (s.homeRulePopulations.map (homeRuleAward s)).sum)],
   [countWhen cities ((budget.map (fun s => s.homeRulePopulations.sum)).getD 0)],
   [countWhen ok ((budget.map (·.statePopulation)).getD 0)],
   [cash otherHousingAgencies],
   [note cities "Apply §146(d)(3)(C) definition"],
   [note ok "Apply §146(e) except paragraph (2)(B)"],
   [note ok "Population under §146(j)"],
   [note true "Rev. Proc. 2024-40 §3.09 supplies 2025 amounts"],
   [note true "Increase each statutory starting amount"],
   [countWhen true 2001,note true "§1(f)(3) base year"],
   [money true 3455000,note true "Round increase down by $5,000"],
   [money true 3,note true "Round increase down by five cents"],
   [note true "12% increase starts in 2026"],
   [money exempt b.eligibleFinanced,note exempt "Allocation exception for the financed portion"],
   [money exempt b.volumeCapBondBasis,note exempt "§146 volume cap"],
   [note exempt "Timely redemption or qualifying refunding"],
   [note (halfFinanced b) "Allocation exception covers the whole building"],
   [money exempt b.landAndBuilding,rateWhen exempt 5000],
   [note true "25% alternative first applies to service in tax years starting after 2025"],
   [note true "The later alternative also tests qualifying new issues"],
   [note true "Post-2025 bond issuance required for the later alternative"],
   [note true "New issues must finance at least 5% for the later alternative"],
   [rateWhen ok 9000,note (budget.any nonprofitReservation) "General awards within non-nonprofit limit"],
   [note nonprofit "Sponsor owns and materially participates in development and operations throughout compliance"],
   [note nonprofit "Qualified nonprofit sponsor"],
   [note (n.any (·.exempt501c3Or4)) "Exempt §501(c)(3) or (4)"],
   [note (n.any (·.agencyFindsIndependent)) "Agency verified independence from for-profit entities"],
   [note (n.any (·.promotesLowIncomeHousing)) "Exempt purpose includes low-income housing"],
   [note (nonprofit && n.any (·.viaWhollyOwnedCorporation)) "Qualifying subsidiary's participation attributed to sponsor"],
   [note (n.any (·.viaWhollyOwnedCorporation)) "Stock entirely owned by eligible nonprofits throughout existence"],
   [note ok "Reserve applies despite state allocation formula"]]

def covenantRows (x : AffordableProperty) : CreditRows :=
  let e := x.extended
  let first := startHousingPeriod x
  let a := x.agency
  let live := continuingCommitment e first 2025
  let contract := e.offer
  let sale := contract.isSome
  let amount := fun (f : ProjectSaleOffer → Nat) => money sale ((contract.map f).getD 0)
  let foreclosure := e.eligibleForeclosure.isSome
  let failed := failedContractProcess e first
  let tailPeriod := foreclosure || failed
  let current := creditForPeriod x
  let used := current.isSome
  let allocation := allocationThrough a x.service.year 2025 (housingPurchase x.buildings.category).isSome
  let full := (current.map (fun c => priceHousing x
    (if c.complianceYear ≤ 10 then c.closingQualified else c.closingQualified-c.initialQualified))).getD 0
  [[note live "Required agreement effective",note (!live) "No annual credit absent valid agreement or cure"],
   [note live "Binding commitment to the allocating agency"],
   [rateWhen live e.agreedFraction,note live "Annual minimum fraction and tenant protections"],
   [note live "Eligible former, current and prospective occupants may enforce in state court"],
   [note live "Transfer all covered building portions to one person"],
   [note live "Do not reject tenant because of voucher or certificate"],
   [note live "Bind successors"],
   [note live "Record restrictive covenant under state law"],
   [money live a.feasibleLimitAndAgreement,note live "Award capped by agreed fraction support need"],
   [money (live && anyBondRelief x.bonds) a.feasibleLimitAndAgreement],
   [note true "Extended use term"],
   [housingDay true e.starts],
   [housingDay true (scheduledCommitmentEnd e first)],
   [housingDay true e.agreedEnd],
   [countWhen true (first+29)],
   [note tailPeriod "Special termination"],
   [housingDay foreclosure (e.eligibleForeclosure.getD x.service),note foreclosure "Genuine foreclosure or deed in lieu"],
   [note failed "End on last day of unsuccessful qualified-contract search"],
   [note e.stricterContractOrStateRule "Stricter agreement or state law controls"],
   [countWhen tailPeriod 3,note tailPeriod "Tenant protection years after termination"],
   [note tailPeriod "No termination of existing tenancy without good cause"],
   [note tailPeriod "Maintain statutory rent limits"],
   [amount (minimumContract e.agreedFraction),
    note (contract.any (acceptableContract e.agreedFraction)) "Bona fide continuing acquisition at required prices"],
   [amount fundedProjectPrice],
   [amount ProjectSaleOffer.debt],
   [amount adjustedInvestorCash],
   [amount ProjectSaleOffer.otherCapital],
   [amount ProjectSaleOffer.projectedCashDistributions],
   [note sale "Verify anti-manipulation regulations including distribution treatment"],
   [amount adjustedInvestorCash],
   [amount ProjectSaleOffer.obligatedInvestorCashInBasis],
   [rateWhen sale ((contract.map (·.inflationAdjustmentBP)).getD 0)],
   [note sale "Cash committed at start and reflected in adjusted basis"],
   [note sale "Exclude annual C-CPI-U growth above 5%. Convert pre-2017 base"],
   [countWhen sale first],
   [rateWhen sale e.agreedFraction],
   [housingDay e.writtenRequest.isSome (e.writtenRequest.getD x.service),
     note e.writtenRequest.isSome "One year from written request after compliance year fourteen"],
   [note (agreementCured e 2025) "Correction within one year. Determination does not affect earlier periods"],
   [note x.administration.identifiedMultibuildingProjectVerified "Apply multibuilding commitment regulations"],
   [note a.inspections.sameJurisdictionAndApprovedPlan "Allocating jurisdiction covers building or is duly authorized"],
   [money true (a.awards.map agencyCharge).sum,note true "Reduce newest awards first for agency overage"],
   [money used ((current.map (·.buildingCredit)).getD 0)],
   [note used "Prorate limited allocation by unreduced annual credit under §42(h)(7)(C)"],
   [money used allocation],
   [money used full],
   [money used full,note used "Compare full annual credit"],
   [note used "Omit monthly reductions from denominator"],
   [note used "Use full rate on growth for denominator"],
   [rateWhen true a.allowablePercentage,money true a.qualifiedBasisCap],
   [note true "Allocation terms"],
   [note true "Agency authorized to allocate housing credits"],
   [note true "Includes US possessions"]]

end TaxLaw.BusinessCreditsLaw
