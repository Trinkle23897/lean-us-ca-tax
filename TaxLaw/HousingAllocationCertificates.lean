import TaxLaw.StateHousingBasisAndSponsor

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open FinancingLaw

def housingSponsorRows (next corp : Bool) (x : OwnerCreditYear) : List Finding :=
  let value := issuedHousingCredit next corp x
  let h := x.highCost
  let enhancedTerms := enhanced next h
  let p := x.pending
  let a := x.certification
  let users := intended (!corp) x.holder
  let r := reservation false p
  let ca := localAccess next x.site
  let share := sharedLocal false x.partnership
  let timely := operatingHousingEdition next x
  let statement := instructionIf timely
  let eligibility := instructionIf (timely && ca == some true)
  let provisional := preliminaryAvailable p && p.finalProjectAmount?.isNone
  let audit := instructionIf (provisional && a.checksCPACalculationsAndAmountAgainstCommitteeRules)
  [stateCreditBasis corp ++ optionalAmount value ++ reviewIf value.isNone "Check effective year, federal compliance, award, agreement, access, sponsor and credit period.",
   instructionIf users.isSome (if x.holder == .partnership then "Claim by partners." else if x.holder == .sCompany then "Claim by shareholders." else "Sole owner claims."),
   instructionIf users.isSome "The owner or owning entity is the sponsor.",
   amountIf timely x.unclaimedProjectCeiling,
   eligibility "Eligible California project.",
   instructionIf (ca == some true && (x.site.federalAllocationByCTCAC || x.site.exclusivelyEligibleFarmworkerSetAside)) "Federal award or farmworker-only exception.",
   ratioIf (ca == some true && x.site.otherwiseQualifiesForFederal42h4B && entireBuilding next x.site.funding) (total146 x.site.funding) x.site.funding.basisBuildingAndLand,
   statement (if share.1 then "Additional state application fee permitted." else "No additional state application fee."),
   instructionIf share.2.1 "Allocate by partnership agreement regardless of economic effect or federal shares.",
   optionalAmount (share.2.2.map Prod.fst) ++ countIf share.2.2.isSome ((share.2.2.map Prod.snd).getD 0),
   instructionIf (x.partnership.stateSetAside && !x.partnership.federalPreliminary) "Farmworker set-aside without federal reservation excluded.",
   optionalAmount p.finalProjectAmount? ++ statement "Certify amount and ownership information to sponsor.",
   instructionIf (a.passThrough && a.committeeFinalToSponsor) "Supply each taxpayer the certificate.",
   optionalAmount (value.filter (fun _ => provisional)) ++ ratioIf provisional p.purchasedOrAssignedShareBP 10000,
   amountIf provisional p.provisionalPercentageTimesReservedBasis,
   amountIf provisional p.taxpayerCertification,
   instructionIf provisional "CTCAC review optional.",
   audit "Check CPA calculations.",
   audit "Check amount against CTCAC rules.",
   instructionIf (r.any (·.2.1)) "Amend affected returns to match final CTCAC award.",
   instructionIf provisional "Sponsor CPA certifies amount, service year and start of federal credit period.",
   instructionIf provisional "Give FTB copy on request.",
   amountIf p.copyDemandedButNotSupplied 0,
   dateIf true ⟨2023,1,1⟩,
   statement "Apply all federal §42 taxpayer elections.",
   instructionIf enhancedTerms.1 "Ordinary DDA or QCT award on unboosted federal basis.",
   shareIf (particularBoost next h && atThirty h) (3*h.eligibleBasis) 10,
   instructionIf (2018 ≤ h.year && (h.subsidizedFarmworkerSpecialRate || (next && h.extraAllocation1B))) "Specified allocation survives federal boost.",
   amountIf enhancedTerms.2.2 h.credit,
   instructionIf enhancedTerms.2.2 "CTCAC determines federal reduction to produce equivalent state credit."]

def housingRatesRows (next : Bool) (x : OwnerCreditYear) : List Finding :=
  let rates := awardedHousingSchedule next x
  let good := rates.isSome
  let r := rateInHousingYear (rates.getD [])
  let y := stateHousingYears x
  let use := fun (pass : Bool) => ratioIf (good && pass) (r y) 10000
  let useRate := fun (pass : Bool) => if next then [use pass] else
    [use pass,ratioIf (good && pass && y < 4) (r y) 10000,ratioIf (good && pass && y == 4) (r 4) 10000]
  let a := x.seniorSite
  let vintage := x.eligibility.inService == 1987
  let restricted := a.servingVeryOrExtremelyLowIncomeWithExistingGovernmentLimit &&
    a.newAgreementYears ≥ 55 && a.averageMaximumBps ≤ 4500 && a.targetedAverageBps ≤ 4500
  List.flatten [
    [use true,use vintage],
    useRate (!vintage && (x.category matches .newUnsubsidized ..)),
    [use (!vintage && (x.category matches .additionalSubsidized))],
    useRate (!vintage && (x.category matches .ordinarySubsidizedOrAtRisk ..)),
    [use (elevated a && (x.category matches .olderSpecial)) ++
       instructionIf x.eligibility.receivesOlderAllowance "Exclude overlapping additional allocation.",
     countIf (a.yearsOld ≥ 15) a.yearsOld,
     instructionIf (restricted || a.housing514or521) "Income restrictions or statutory rural financing.",
     countIf restricted a.newAgreementYears ++ ratioIf restricted a.targetedAverageBps 10000,
     instructionIf a.housing514or521 "Housing Act §514 or §521.",
     instructionIf a.ordinaryCreditsInsufficientBecauseOfLowAppraisal "Low appraisal and insufficient ordinary credit.",
     instructionIf a.willCompleteSubstantialRehabilitation "Substantial rehabilitation commitment."]
  ]

def unitsUnderAssistance (x : Risk) (k : Aid) : Finding :=
  countIf (listed (k,x.localReceivedForBindingRentsAndTenantCeilings))
    ((x.mutuallyExclusiveUnitGroupsByAllAssistance.filter fun g => g.2.contains k).map Prod.fst).sum

def convertedProjectRows (next : Bool) (x : OwnerCreditYear) : List Finding :=
  let r := x.conversion
  let count := unitsUnderAssistance r
  let units := served r
  let occupied := r.rentAndIncomeRestrictionsApartFromLocalStabilization && units > 0
  let rate := (awardedHousingSchedule next x).getD []
  [instructionIf (convertible r) "At risk of conversion.",ratioIf (r.multifamilyRental && units > 0) (aided r) units,
   count .projects8,count .below221d3,count .national236,count .supplement101,count .housing514_515_516_533_538,
   count .taxCreditHousing,count .hcdLoanGrant,count .housing202,count .bonds142d,count .bonds147,
   count .community1974TitleI,count .cranstonTitleII,count .homelessIVOrV,
   instructionIf r.localReceivedForBindingRentsAndTenantCeilings "County or city exchange for binding rent and income limits.",
   count .cityTaxIncrement,count .localTrust,count .publicPropertyAtOrBelowMarket,count .localDensityOrIncentives,
   instructionIf true "Exclude tenant vouchers and local rent control alone.",
   ratioIf occupied r.lowerIncomeInitialOccupancyUnits units,
   countIf r.nonexcludedExpiryOrInsuredPrepaymentOrSubsidyTerminationWithinFiveYearsEitherSide 5,
   instructionIf r.regulatoryAgreementOnAcquisition "§42 and agency restrictions bind purchaser.",
   instructionIf r.satisfies42eIgnoring3AiiI "Apply §42(e) except (3)(A)(ii)(I).",
   ratioIf ((x.category matches .farmworker) && !rate.isEmpty) (rateInHousingYear rate (stateHousingYears x)) 10000]
end TaxLaw.CorporateEarningsLaw
