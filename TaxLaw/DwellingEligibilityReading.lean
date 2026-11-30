import TaxLaw.HousingBasisReading

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

def rentAndOccupancyRows (q : DwellingClaim) : CreditRows :=
  let x := q.property
  let p := x.policy
  let r := currentRoster x
  let us := r.units
  let low := restrictedUnits p us
  let verified := rosterMeasured r
  let passed := verified && projectPasses p r
  let terms := us.map RentalUnit.charges
  let total := fun (f : RentalCharges → Nat) => money verified (terms.map f).sum
  let count := fun (f : RentalUnit → Bool) => countWhen verified (us.filter f).length
  let average := p.election == .designatedAverage
  let designations := low.map RentalUnit.designated ++ r.otherDesignations
  let skew := p.deepSkew142d4B
  let subsidy := terms.any (·.statutoryCombinedLimit.isSome)
  let multi := x.administration.identifiedMultibuildingProjectVerified
  let deemed := x.administration.deemedService
  let purchase := terms.any (·.refundablePurchasePayment > 0)
  [[note true "Project occupancy and tenant eligibility"],
   [note passed "Meets elected set-aside",note (verified && !passed) "Fails the elected project test"],
   [note (p.election == .twentyFifty) "20% of units at 50% of area median income"],
   [rateWhen (p.election == .ordinarySixty) (if p.newYorkCity then 2500 else 4000),
    note (p.election == .ordinarySixty) "Household limit of 60% of area median income"],
   [rateWhen average (if p.newYorkCity then 2500 else 4000)],
   [note average "Use designated limits within the certified qualifying group"],
   [countWhen average designations.length],
   [rateWhen (average && passed) (DRD.ratio 100 designations.length designations.sum),
    note average "Group average at most 60%"],
   [note average "Designations run from 20% to 80% in ten-point steps"],
   [note true "Irrevocable election. Mixed residential use is permitted"],
   [count validatedRent,note verified "Limit gross rent to 30% of imputed income subject to earliest-period floor"],
   [total grossRestrictedRent],
   [total RentalCharges.exemptRentalAssistance,note verified "Exclude §8 and comparable assistance"],
   [total RentalCharges.utilityAllowance,note verified "Include utility allowance"],
   [total RentalCharges.inseparableQualifiedSupport,note verified "Exclude inseparable qualified support fees"],
   [total RentalCharges.remitted515,note verified "Exclude corresponding §515 remittances"],
   [note verified "Planned independent-living support. SRO and transitional projects also include permanent housing assistance"],
   [countWhen verified (us.map imputedHalfPersons).sum,note verified "Household size for rent limits measured in half persons"],
   [count (·.bedrooms == 0),note verified "Impute one person for a studio"],
   [count (·.bedrooms > 0),note verified "Impute 1.5 persons per separate bedroom"],
   [note (skew && x.bonds.remaining103Financing) "Apply imputed limit under §142(d)(4)(B)(ii) for eligible bond financing"],
   [count (fun u => u.income > u.householdLimit && unitQualifies p u)],
   [count (fun u => !average && requiresNextUnit p u),note (!average && !skew) "Above 140%, check comparable or smaller unit"],
   [count (fun u => average && requiresNextUnit p u),note (average && !skew) "Apply 140% to the greater of two limits"],
   [note average "60% of area median for the household"],
   [note average "Designated income limit for this unit"],
   [count (fun u => requiresNextUnit p u && u.subsequentResidentsInBuilding.any (replacementFails p)),
    note average "Ineligible new comparable or smaller tenant ends increased-income protection"],
   [rateWhen skew 17000],
   [note (skew && !average) "Test any new low-income unit tenant against 40%"],
   [note (skew && average) "Test any new low-income unit tenant against the lesser of 40% and the required designation"],
   [note average "Determine the replacement unit's designation"],
   [note (average && us.any (fun u => u.subsequentResidentsInBuilding.any (·.qualifiedBeforeVacated)))
      "Former low-income unit retains its designated limit"],
   [note average "Otherwise use the designation needed to maintain the 60% average"],
   [count (fun u => u.income > u.householdLimit && specialRent u.charges),note subsidy "Protection where excess rent arises only from an income increase"],
   [total RentalCharges.federalAssistance],
   [note subsidy "Federal assistance plus gross rent cannot exceed the counterfactual total"],
   [note subsidy "Compute assuming occupants within limit"],
   [note subsidy "Assume rent restriction"],
   [note subsidy "Federal statute must mandate the result on both applicable dates"],
   [note (projectPasses p x.firstClose) "Project qualified by first credit-year close"],
   [note deemed.isSome "Elected co-qualification with buildings in the statutory twelve-month window"],
   [note deemed.isSome "Additional buildings share the prior building deadline"],
   [housingDay deemed.isSome (deemed.getD x.service)],
   [note multi "Later building qualification"],
   [note multi "Except first building in service"],
   [note multi "Except covered twelve-month cohort of a prior qualified building"],
   [note multi "Remaining project must qualify independently at service of the later building"],
   [note multi "Buildings identified by end of first project calendar year",
    note (!multi) "Single building project"],
   [note true "Apply §142(d)(2)–(7) with specified exceptions, §6652(j) and §42 gross rent"],
   [note (housingPeriod x > 15) "May elect to exclude building after its compliance period"],
   [note purchase "De minimis voluntary payments for future purchase permitted"],
   [note purchase "Refund payments when occupancy ends"],
   [note purchase "Purchase must wait until compliance period ends"],
   [total RentalCharges.refundablePurchasePayment,note purchase "Include purchase payments in gross rent"],
   [note multi "Scattered sites can form one project if all dwellings are rent restricted"],
   [note true "Waiver requires application and authorization"],
   [note (q.recapture.any (·.agencyWaivesSetAsideError)) "Recapture waived for de minimis project error"],
   [note (x.administration.incomeRecertificationWaiver && low.length == us.length) "All-low-income annual recertification waiver"],
   [note true "Permitted preferences under the general public use requirement"],
   [note true "Special needs"],
   [note true "Group favored by a qualifying federal or state housing program or policy"],
   [note true "Artistic or literary activity"]]

def housingDefinitionRows (x : AffordableProperty) : CreditRows :=
  let b := x.bonds
  let p := x.policy
  let us := (currentRoster x).units
  let count := fun (f : RentalUnit → Bool) => countWhen true (us.filter f).length
  let student := fun (k : StudentUse) => count (·.student == k)
  let owner := us.length ≤ 4 && p.ownerOrRelatedResides
  let action := p.publicOrNonprofitActionPlan
  let temporary := p.transitionalHomelessProject24Months
  let offer := x.extended.offer
  let right := offer.any (·.firstRefusalEligibleHolder)
  let amount := fun (f : ProjectSaleOffer → Nat) => money right ((offer.map f).getD 0)
  [[note true "Building, credit and compliance definitions"],
   [countWhen true (startHousingPeriod x+14),note true "Fifteen years starting with the credit period"],
   [note b.remaining103Financing "Outstanding current or prior §103 operating or building financing counts as subsidy"],
   [money true b.excludeProceeds,note (b.excludeProceeds > 0) "Exclude elected proceeds from basis and subsidy test"],
   [note b.constructionException "Short-term construction obligation excluded"],
   [note b.constructionException "Building identified at issuance"],
   [note b.constructionException "Redeemed before service"],
   [countWhen true (restrictedUnits p us).length],
   [count validatedRent],
   [count (retainsUnit p)],
   [count (fun u => u.suitable && (u.nontransient || u.monthlySingleRoom || activeTransition p u))],
   [count (·.suitable),note true "Verify local building, health and safety codes"],
   [count (activeTransition p),note temporary "Sleeping, bath and kitchen facilities required"],
   [note temporary "Exclusively transition homeless individuals to independent living within 24 months"],
   [note temporary "Government or qualified nonprofit provides housing and support for permanent placement"],
   [count (·.monthlySingleRoom),note true "Monthly SRO tenancy alone does not disqualify"],
   [note (owner && !action) "Exclude all units in owner-occupied building of four or fewer dwellings"],
   [note owner "Occupying owner"],
   [note owner "Apply related-person restriction"],
   [count (·.student != .excluded),note true "Apply student exceptions"],
   [note true "Individual student categories"],
   [student .assistanceIV],
   [student .formerFoster],
   [student .jobTraining],
   [note true "Permitted all-full-time-student households"],
   [student .eligibleSingleParent,note true "Apply statutory dependency restrictions to parent and children"],
   [student .marriedJoint],
   [note action "Public or qualified nonprofit development plan exception to small owner-occupied building rule"],
   [rateWhen action (housingFraction p (unitMeasures p us)),note action "Limit to 80% of unit fraction"],
   [count (fun u => action && u.daysNotRented ≥ 90),note action "Deem owner occupancy from the first vacant day"],
   [note (housingPurchase x.buildings.category).isNone "Original use or separately treated rehabilitation"],
   [note (housingPurchase x.buildings.category).isSome "Existing building"],
   [rateWhen x.holding.estateOrTrust x.holding.portionBP,note x.holding.estateOrTrust "Allocate credit and recapture by estate or trust income"],
   [note (offer.any (fun a => a.firstRefusalEligibleHolder && a.refusalPrice ≥ refusalMinimum a))
     "Post-compliance first refusal for qualifying tenants, manager, nonprofit or government"],
   [amount refusalMinimum],
   [amount ProjectSaleOffer.securedPrincipalOutsideFiveYears],
   [amount ProjectSaleOffer.taxesOnSale],
   [note right "Only federal income tax may include an additional tax on the tax-price component"],
   [note (p.ruralNonmetroFloor && !anyBondRelief b) "Use greater of rural area and national nonmetro median"],
   [note true "2009 grant exchange reduced that year's state ceiling"],
   [note true "Exclude exchange grants from basis reductions"]]

end TaxLaw.BusinessCreditsLaw
