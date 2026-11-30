import TaxLaw.MarketEntries
import TaxLaw.HousingTransfer
import TaxLaw.EarlierAllocations
import TaxLaw.IncomeBeforeMinimum
import TaxLaw.CollegeAccessPool
import TaxLaw.ElectionContinuityForS
import TaxLaw.AffordableCorporateClaims

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive InsuranceEdition where
  | application | laterTrade | fixedRate
  deriving Repr, DecidableEq, ToJson, FromJson

structure InsuranceAwards where
  edition : InsuranceEdition := .application
  premiumTaxCapacity : Option Nat := none
  housingCarryIn : Nat := 0
  holder : Option (FinancingLaw.Holder) := none
  localAward : Option (FinancingLaw.LocalProject) := none
  preview : Option (FinancingLaw.PendingAward) := none
  agency : Option (FinancingLaw.AgencyProcess) := none
  boosted : Option (FinancingLaw.HighCostBoost) := none
  rates : Option (FinancingLaw.EligibilityCA × Incentives.Plan) := none
  generated : Option (FinancingLaw.AwardInfo) := none
  special : Option (FinancingLaw.Older) := none
  convert : Option (FinancingLaw.Risk) := none
  assistance : Option (FinancingLaw.Aid × Bool) := none
  distribute : Option (FinancingLaw.Cash) := none
  basisChange : Option (FinancingLaw.Increase) := none
  modifiedH : Option (Nat × String) := none
  budget : Option (FinancingLaw.PoolCA) := none
  extraPool : Option (FinancingLaw.Supplement) := none
  rounds : Option (FinancingLaw.Round) := none
  lastRound : Option (FinancingLaw.LastRound) := none
  remedies : Option (FinancingLaw.Rights) := none
  preference : Option (FinancingLaw.Preference) := none
  remainder : Option (Nat × Nat) := none
  dates : Option (FinancingLaw.AllocationDate) := none
  selling : Option (FinancingLaw.Trade) := none
  project : Option DwellingClaim := none
  pact : Option FinancingLaw.Sharing := none
  college : Option StateCreditLaw.Admission := none
  deriving Repr, FromJson, ToJson

structure InsuranceCredits where
  holder : Option (FinancingLaw.Users)
  localAward : Option (Bool)
  preview : Option (Nat × Bool × Bool)
  agency : Option (Bool × Bool)
  boosted : Option (Bool × Bool × Bool)
  rates : Option (List Nat)
  generated : Option (Nat)
  special : Option (Bool)
  convert : Option (Bool)
  assistance : Option (Bool)
  distribute : Option (Nat × Nat)
  basisChange : Option (Nat)
  modifiedH : Option (FinancingLaw.ExceptionH)
  budget : Option (FinancingLaw.BudgetTotals)
  extraPool : Option (Bool × Bool)
  rounds : Option (Bool × Bool × Bool)
  lastRound : Option (Bool × Nat)
  remedies : Option (FinancingLaw.Remedies)
  preference : Option (Bool × List Bool)
  remainder : Option (Nat × Nat)
  dates : Option (FinancingLaw.ProvisionDates)
  selling : Option (FinancingLaw.CreditSale)
  pact : Option (Bool × Bool × Option (Nat × Nat))
  college : Option StateCreditLaw.AccessAllocation
  project : Option HousingCurrent
  annualUsedAndCarry : Option (Nat × Nat)
  deriving Repr, DecidableEq, ToJson

def processInsuranceCredits (x : InsuranceAwards) : InsuranceCredits :=
  let early := x.edition == .application
  let fixed := x.edition == .fixedRate
  let excluded := !early && x.lastRound.any (·.forRequiredH2AHousing)
  let award := if excluded then some 0 else x.generated.bind (FinancingLaw.localGenerated fixed)
  let sold := x.selling.bind (FinancingLaw.tradeReport (early,true))
  let annual : Option (Nat × Nat) := do
    let limit ← x.premiumTaxCapacity
    let earned ← award
    guard (x.selling.isNone || sold.isSome)
    guard (x.rates.isNone || (x.rates.bind (FinancingLaw.validateAward (fixed,true))).isSome)
    guard (x.dates.all (·.federal42StillInForce) && !x.preview.any (·.copyDemandedButNotSupplied))
    let disposed := (sold.map FinancingLaw.CreditSale.soldWithSellerOnlyLiabilityAndBuyerUse).getD 0
    guard (disposed ≤ earned)
    return FinancingLaw.carryState (earned - disposed + x.housingCarryIn,limit)
  { holder := x.holder.bind (FinancingLaw.intended false)
    localAward := x.localAward.bind (FinancingLaw.locationTest (fixed,true))
    preview := x.preview.bind (FinancingLaw.reservation true)
    agency := x.agency.map (FinancingLaw.agencyProcess)
    boosted := x.boosted.map (FinancingLaw.enhanced fixed)
    rates := x.rates.bind (FinancingLaw.validateAward (fixed,true))
    generated := award
    special := x.special.map (FinancingLaw.elevated)
    convert := x.convert.map (FinancingLaw.convertible)
    assistance := x.assistance.map (FinancingLaw.listed)
    distribute := x.distribute.bind (FinancingLaw.retainOrRestrict)
    basisChange := x.basisChange.bind (FinancingLaw.addedYears fixed)
    modifiedH := x.modifiedH.map (FinancingLaw.apply42hCA)
    budget := x.budget.bind (FinancingLaw.funding)
    extraPool := x.extraPool.map (FinancingLaw.specialFunding)
    rounds := x.rounds.map (FinancingLaw.roundRules early)
    lastRound := x.lastRound.map (FinancingLaw.farmRelease early)
    remedies := x.remedies.bind (FinancingLaw.regulate)
    preference := x.preference.bind (FinancingLaw.prioritize)
    remainder := x.remainder.map (FinancingLaw.carryState)
    dates := x.dates.bind (FinancingLaw.effectiveDates .insurer)
    selling := sold
    pact := x.pact.map (FinancingLaw.sharedLocal true)
    college := x.college.bind (StateCreditLaw.admit true)
    project := x.project.bind creditToOwner
    annualUsedAndCarry := annual }

def applyProcessInsuranceCredits (x : InsuranceAwards) := some (processInsuranceCredits x)
def carrierAwards (v : InsuranceEdition) : InsuranceAwards :=
  { edition := v, holder := some .ordinaryCompany, project := some (affordableFiling 2025).project
    generated := some ⟨.newUnsubsidized 800 800 800, 1, 9000,100000,true⟩
    lastRound := some ⟨true,false,13000,false⟩, premiumTaxCapacity := some 7000
    college := some ⟨⟨2025,5000,3000,true⟩,2000,2025⟩ }

theorem insurer_versions_change_rate_and_release :
    (processInsuranceCredits (carrierAwards .application)).annualUsedAndCarry = some (7000,1000) ∧
    (processInsuranceCredits (carrierAwards .fixedRate)).annualUsedAndCarry = some (7000,2000) ∧
    (processInsuranceCredits (carrierAwards .application)).lastRound = some (false,13000) ∧
    (processInsuranceCredits (carrierAwards .laterTrade)).lastRound = some (false,0) := by decide +kernel

def insuranceClass : Incentives.Plan → Nat
  | .newUnsubsidized .. => 0
  | .additionalSubsidized => 1
  | .ordinarySubsidizedOrAtRisk .. => 2
  | .olderSpecial => 3
  | .farmworker => 4

def insuranceHousingItems (version : InsuranceEdition) (input : InsuranceAwards) : TradeRows :=
  let x := {input with edition := version}
  let early := version == .application
  let fixed := version == .fixedRate
  let v := processInsuranceCredits x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  let aid (a : FinancingLaw.Aid) := ok (x.assistance.any (fun z => z.1 == a && FinancingLaw.listed z))
  let plan := (x.rates.map Prod.snd).orElse (fun _ => x.generated.map (·.category))
  let rateCategory (k : Nat) := ok (plan.any fun p => insuranceClass p == k)
  let curve := if x.rates.isSome then v.rates else plan.bind (FinancingLaw.firstAndResidual fixed)
  let amountRates (category n : Nat) := fractionProjection (if plan.any (fun p => insuranceClass p == category) then curve.bind (fun t => t[n]?) else none) (fun k => (Int.ofNat k,10000))
  List.flatten
    [List.flatten
         [[[cashProjection v.generated (fun z => z)],
           [ok v.holder.isSome],
           [ok v.holder.isSome],
           [cashProjection x.generated (fun z => z.authorizedAllocation)],
           [ok (v.localAward.any (fun z => z))],
           [ok (x.localAward.any (fun z => z.federalAllocationByCTCAC))],
           [ok (x.localAward.any (fun z => z.otherwiseQualifiesForFederal42h4B && FinancingLaw.entireBuilding fixed z.funding))],
           [ok (v.pact.any (fun z => z.1))],
           [ok (v.pact.any (fun z => z.2.1))],
           [ok (x.pact.any (fun z => z.stateSetAside && !z.federalPreliminary))],
           [ok (x.agency.any (fun z => z.committeeFinalToSponsor))],
           [ok (x.agency.any (fun z => z.passThrough && z.finalForwardedToAllTaxpayers))],
           [fractionProjection v.preview (fun z => (Int.ofNat z.1,10000))],
           [cashProjection x.preview (fun z => z.provisionalPercentageTimesReservedBasis)],
           [cashProjection x.preview (fun z => z.taxpayerCertification)]],
          List.replicate 3 [ok (x.agency.any (fun z => z.checksCPACalculationsAndAmountAgainstCommitteeRules))],
          [[ok (v.preview.any (fun z => z.2.1))],
           [ok (x.preview.any (fun z => z.completeSponsorCPAFiledAndProvided))],
           [ok (v.preview.any (fun z => z.2.2))],
           [ok (x.preview.any (fun z => z.copyDemandedButNotSupplied))],
           [ok (x.preview.any (fun z => z.taxYear ≥ 2023))],
           [ok (x.agency.any (fun z => z.honorsEvery42Election))],
           [ok (v.boosted.any (fun z => z.1))],
           [ok (x.boosted.any (fun z => FinancingLaw.particularBoost fixed z && FinancingLaw.atThirty z))],
           [ok (x.boosted.any (fun z => z.year ≥ 2018 && (z.subsidizedFarmworkerSpecialRate || (fixed && z.extraAllocation1B))))],
           [ok (v.boosted.any (fun z => z.2.2))],
           [ok (v.boosted.any (fun z => z.2.2))],
           [cashProjection v.generated (fun z => z)]]],
     (if fixed then [[rateCategory 0, amountRates 0 0, amountRates 0 3],
        [rateCategory 1, amountRates 1 0, amountRates 1 3],
        [rateCategory 2, amountRates 2 0, amountRates 2 3]] else [[rateCategory 0],
        [amountRates 0 0, amountRates 0 1, amountRates 0 2],
        [amountRates 0 3],
        [rateCategory 1],
        [rateCategory 2],
        [amountRates 2 0, amountRates 2 1, amountRates 2 2],
        [amountRates 2 3]]),
     List.flatten
         [[[ok (v.special.getD false), rateCategory 3],
           [ok (x.special.any (fun z => z.yearsOld ≥ 15))],
           [ok (x.special.any (fun z => z.housing514or521 || z.servingVeryOrExtremelyLowIncomeWithExistingGovernmentLimit))],
           [ok (x.special.any (fun z => z.servingVeryOrExtremelyLowIncomeWithExistingGovernmentLimit && z.newAgreementYears ≥ 55 && z.averageMaximumBps ≤ 4500 && z.targetedAverageBps ≤ 4500))],
           [ok (x.special.any (fun z => z.housing514or521))],
           [ok (x.special.any (fun z => z.ordinaryCreditsInsufficientBecauseOfLowAppraisal))],
           [ok (x.special.any (fun z => z.willCompleteSubstantialRehabilitation))],
           [ok (v.convert.any (fun z => z))],
           [ok (x.convert.any (fun z => z.multifamilyRental && 2*FinancingLaw.aided z ≥ FinancingLaw.served z))],
           [aid .projects8],
           [aid .below221d3],
           [aid .national236],
           [aid .supplement101],
           [aid .housing514_515_516_533_538],
           [aid .taxCreditHousing],
           [aid .hcdLoanGrant],
           [aid .housing202],
           [aid .bonds142d],
           [aid .bonds147],
           [aid .community1974TitleI],
           [aid .cranstonTitleII],
           [aid .homelessIVOrV],
           [ok (x.convert.any (fun z => z.localReceivedForBindingRentsAndTenantCeilings))],
           [aid .cityTaxIncrement],
           [aid .localTrust],
           [aid .publicPropertyAtOrBelowMarket],
           [aid .localDensityOrIncentives],
           [ok (x.assistance.any (fun z => z.1 == .tenantVoucher || z.1 == .localRentControlOnly))],
           [ok (x.convert.any (fun z => 2*z.lowerIncomeInitialOccupancyUnits ≥ FinancingLaw.served z))],
           [ok (x.convert.any (fun z => z.nonexcludedExpiryOrInsuredPrepaymentOrSubsidyTerminationWithinFiveYearsEitherSide))],
           [ok (x.convert.any (fun z => z.regulatoryAgreementOnAcquisition))],
           [ok (x.convert.any (fun z => z.satisfies42eIgnoring3AiiI))],
           [rateCategory 4],
           [cashProjection v.distribute (fun z => z.1)],
           [cashProjection v.distribute (fun z => z.1)],
           [cashProjection x.distribute (fun z => FinancingLaw.equityCash z)],
           [cashProjection x.distribute (fun z => z.paidEquityExcludingUnpaidInvestorNotes)],
           [cashProjection x.distribute (fun z => z.firstYearClosingAdjustedBasis/5)],
           [cashProjection x.distribute (fun z => z.electedOtherCashUsingFloorSpaceOperatingCosts)],
           [cashProjection x.distribute (fun z => if z.complianceYear ≤ 15 then z.accumulatedFromUnavailableFirstFiveDistributions else 0)],
           [cashProjection v.distribute (fun z => z.1)],
           [cashProjection v.distribute (fun z => z.2)],
           [countIf x.generated.isSome 4],
           [countIf x.generated.isSome 4],
           [traceIf x.generated.isSome "Omit federal first-year proration"],
           [cashProjection v.basisChange (fun z => z)],
           [cashProjection v.basisChange (fun z => z)],
           [ok (v.modifiedH.any (fun z => z == .chargeWholeFourYears))],
           [ok (v.modifiedH.any (fun z => z == .chargeWholeFourYears))],
           [cashProjection x.budget (fun z => z.allFourYearsOfAwardsThisYear)],
           [ok (v.modifiedH.any (fun z => z == .waived))],
           [fractionProjection v.budget (fun z => (Int.ofNat z.totalUSD.1,z.totalUSD.2)), ok (v.budget.any (·.withinCombinedCeiling))],
           [fractionProjection x.budget (fun z => (Int.ofNat (FinancingLaw.ordinaryPool z),z.urbanCPI2001))],
           [cashProjection x.budget (fun z => FinancingLaw.fullSupplement z)],
           [ok (v.extraPool.any (fun z => z.1))],
           [ok (x.extraPool.any (fun z => z.year == 2020 && z.minimum42and142andBothCommittees && z.canCommenceWithinDays ≤ 180))]],
          List.replicate 6 [ok (x.rounds.any (fun z => z.year ≥ 2021 && z.allCostsUnitsDensityProximityLocationAffordabilityAndUpdatedDefinitionsConsidered))],
          [[ok (x.rounds.any (fun z => z.year == 2021 && z.updatedBondSurveyCompletedBeforeCDLACApplications))],
           [ok (x.rounds.any (fun z => z.consideredMaximumNeedsAndFiveAmenityPointsForFarmworkers))]]],
     (if early then [] else [[ok (x.rounds.any (·.consideredFarmworkerHousingTypeAndRuralAmenityPoints))]]),
     [[cashProjection v.budget (fun z => z.mixedProgramUpperBound)],
        [fractionProjection v.budget (fun z => (Int.ofNat z.insideSupplementFarmworkerInTwentieths,20))],
        [cashProjection v.lastRound (fun z => z.2)],
        [num (x.budget.bind FinancingLaw.PoolCA.legislatedFarmworkerAfter2034?)],
        [ok (x.extraPool.any (fun z => z.cdlacCompetition))],
        [ok (v.extraPool.any (fun z => z.2))],
        [ok (x.extraPool.any (fun z => z.amountUnallocatedAfterLastCDLACRound))],
        [cashProjection x.budget (fun z => z.stillUnusedPriorYears)],
        [cashProjection x.budget (fun z => z.returnedBecauseUntimelyOrByMutualCancellation)],
        [val x.budget.isSome 500000],
        [cashProjection x.budget (fun z => z.unallocatedOrReturnedFromFormerFarmworkerCredits)]],
     (if early then [] else [[ok (v.lastRound.any (·.1))]]),
     [[countIf x.generated.isSome 30],
        [ok (v.remedies.any (fun z => !z.apply42j))],
        [ok (x.remedies.any (fun z => z.agreement.committeeAndSponsorSubordinateWhereRequired))],
        [ok (x.remedies.any (fun z => z.agreement.termYears ≥ 30))],
        [ok (x.remedies.any (fun z => z.agreement.recordedInProjectCounty))],
        [ok (x.remedies.any (fun z => z.agreement.identifiesStateAndLocalEnforcers))],
        [ok (v.remedies.any (fun z => z.enforceInStateCourt))],
        [ok (x.remedies.any (fun z => z.agreement.beneficiaryRightsAndModified42Included))],
        [ok (v.remedies.any (fun z => z.sponsorMustNotifyCommitteeOrDesignee))],
        [ok (v.remedies.any (fun z => z.sponsorExpressRightToKeepRents))],
        [ok (v.remedies.any (fun z => z.rentCollectionPossessionSpecificPerformanceReceiverOrOtherRelief))],
        [ok (v.rounds.any (fun z => z.1))],
        [ok (x.rounds.any (fun z => z.qualifiedPlanFollowing42m1BC))],
        [ok (x.preference.any (fun z => FinancingLaw.atApplication z.atFiling))],
        [ok (x.preference.any (fun z => FinancingLaw.atApplication z.atFiling))],
        [ok (x.preference.any (fun z => z.atFiling.regionalNeedAndDemand))],
        [ok (x.preference.any (fun z => z.atFiling.sufficientFinanceAndExtendedOperations))],
        [ok (x.preference.any (fun z => 2*z.atFiling.enforceableCommitment ≥ z.atFiling.totalEstimatedFinancing))],
        [ok (x.preference.any (fun z => z.atFiling.siteControlMaintained))],
        [ok (x.preference.any (fun z => z.atFiling.zoningCompliance))],
        [ok (x.preference.any (fun z => z.atFiling.teamExperienceAndCapacity))],
        [ok (x.preference.any (fun z => z.atFiling.feasibilityDemonstratedIncludingDevelopmentFeeLimit))],
        [ok (v.preference.any (fun z => z.1))],
        [ok (x.preference.any (fun z => z.affordableToLowestIncomes))],
        [ok (x.preference.any (fun z => z.longestCommitment))],
        [ok (v.preference.any (fun z => z.2.any id))],
        [ok (v.preference.any (fun z => z.2[0]?.getD false))],
        [ok (v.preference.any (fun z => z.2[1]?.getD false))],
        [ok (v.preference.any (fun z => z.2[2]?.getD false))],
        [ok (v.preference.any (fun z => z.2[3]?.getD false))],
        [ok (v.preference.any (fun z => z.2[4]?.getD false))],
        [ok (x.preference.any (fun z => z.extraCreditG1B))],
        [ok (x.rounds.any (fun z => !z.prefersEarlySubmissions))],
        [ok (x.agency.any (fun z => z.reports42lToFTB))],
        [ok (x.agency.any (fun z => z.reports42lToFTB))],
        [cashProjection (v.annualUsedAndCarry.orElse fun _ => v.remainder) (fun p => Int.ofNat p.2)],
        [ok (v.dates.any (fun z => z.extension11407a))],
        [ok (v.dates.any (fun z => !z.accelerate11407c))],
        [ok (v.selling.any (fun z => z.saleAuthorized))],
        [ok (x.selling.any (fun z => 5*z.consideration ≥ 4*z.offered))]],
     (if early then [[ok (x.selling.any (fun z => !z.electedInApplication))]] else []),
     [[ok (v.selling.any (fun z => z.sellerTimelyAndComplete))],
        [ok (v.selling.any (fun z => z.committeeAnnualListing))],
        [ok (x.selling.any (fun z => z.allBuyersUnrelated))],
        [cashProjection v.selling (fun z => z.soldWithSellerOnlyLiabilityAndBuyerUse)],
        [ok (v.agency.any (fun z => z.2))],
        [ok (v.dates.any (fun z => z.continuesUnderExpressRule))]]]

def housingInsurer12207Rows (x : InsuranceAwards) : TradeRows :=
  let v := processInsuranceCredits x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[cashProjection v.college (fun z => z.award.earned)],
   [cashProjection v.college (fun z => z.sharedBalance)],
   [traceIf x.college.isSome "Certify under the shared ceiling in order of receipt"],
   [traceIf x.college.isSome "Certify under the shared ceiling in order of receipt"],
   [num (v.college.map (fun z => z.certifyWithinDays))],
   [num (v.college.map (fun z => z.agencyCopyDue))],
   [traceIf x.college.isSome "Adopt necessary or appropriate regulations"],
   [ok (v.college.any (fun z => !z.subjectToAPA))],
   [cashProjection v.college (fun z => z.current.carried)],
   [traceIf x.college.isSome "College Access Tax Credit"],
   [dateIf x.college.isSome ⟨2028,12,1⟩]]

def housingInsurer12206ARows (x : InsuranceAwards) : TradeRows :=
  insuranceHousingItems .application x

def housingInsurer12206BRows (x : InsuranceAwards) : TradeRows :=
  insuranceHousingItems .laterTrade x

def housingInsurer12206CRows (x : InsuranceAwards) : TradeRows :=
  insuranceHousingItems .fixedRate x

def insurerAllowancesCalcRule (k : String) (x : InsuranceAwards) : Option (Resolution InsuranceCredits) := do
  guard (["CA:12207@RTC12207.20229762","CA:12206@RTC12206.20237393.5","CA:12206@RTC12206.20269312","CA:12206@RTC12206.20269312.5"].contains k)
  let r ← applyProcessInsuranceCredits x
  return .onlyWhen true r r

theorem insurerAllowancesCalc_exact (k : String) (x : InsuranceAwards) (r : InsuranceCredits) :
    resolve (insurerAllowancesCalcRule k) x = some r ↔ permits (insurerAllowancesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive InsurerAllowancesQuestion where
  | housingInsurer12207 (facts : InsuranceAwards)
  | housingInsurer12206A (facts : InsuranceAwards)
  | housingInsurer12206B (facts : InsuranceAwards)
  | housingInsurer12206C (facts : InsuranceAwards)
  deriving Repr, ToJson, FromJson

def insurerAllowancesPlan : InsurerAllowancesQuestion → Plan TradeEffect
  | .housingInsurer12207 x => ⟨"CA:12207@RTC12207.20229762",housingInsurer12207Rows x⟩
  | .housingInsurer12206A x => ⟨"CA:12206@RTC12206.20237393.5",housingInsurer12206ARows x⟩
  | .housingInsurer12206B x => ⟨"CA:12206@RTC12206.20269312",housingInsurer12206BRows x⟩
  | .housingInsurer12206C x => ⟨"CA:12206@RTC12206.20269312.5",housingInsurer12206CRows x⟩

abbrev insurerAllowancesRule := readPlan insurerAllowancesPlan
theorem insurerAllowances_cases (k : String) (x : InsurerAllowancesQuestion) (v : Judgments TradeEffect) :
    resolve (insurerAllowancesRule k) x = some v ↔ permits (insurerAllowancesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
