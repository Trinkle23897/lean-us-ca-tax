import TaxLaw.MarketEntries
import TaxLaw.IncomeBeforeMinimum
import TaxLaw.TaxFreeInterestOnSale
import TaxLaw.ElectionContinuityForS
import TaxLaw.TribalPurposeAndCatch

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure IssueHousing where
  mortgageClass : Option (Issue.LoanProgram) := none
  cure : Option (FinancingLaw.Defects) := none
  payback : Option (FinancingLaw.Redemption) := none
  building : Option (FinancingLaw.Buildings) := none
  owner : Option (FinancingLaw.Ownership) := none
  vintage : Option (FinancingLaw.DatedMortgage) := none
  table : Option (FinancingLaw.DatedMortgage × FinancingLaw.Locality) := none
  purchase : Option (FinancingLaw.PriceTest) := none
  familyRatio : Option (FinancingLaw.Medians) := none
  income : Option (FinancingLaw.Household) := none
  loanPool : Option (FinancingLaw.Pool) := none
  available : Option (FinancingLaw.Availability) := none
  contract : Option (FinancingLaw.Deed) := none
  designated : Option (FinancingLaw.AreaDesignation) := none
  cost : Option (FinancingLaw.Cost × Bool) := none
  upgrade : Option (FinancingLaw.Improvements) := none
  work : Option (FinancingLaw.Rehabilitation) := none
  secondary : Option (FinancingLaw.Secondary × Bool) := none
  receipt : Option (FinancingLaw.HouseOffer) := none
  charge : Option (Issue.Event) := none
  paid : Option (Issue.Event) := none
  testing : Option (Nat × Nat) := none
  modified : Option (FinancingLaw.Magnitudes) := none
  indexing : Option (Nat × Nat) := none
  conveyance : Option (FinancingLaw.Conveyance) := none
  disclosure : Option (FinancingLaw.Notice) := none
  feeList : Option (FinancingLaw.Fees) := none
  earnings : Option (FinancingLaw.Surplus) := none
  margin : Option (FinancingLaw.Spread) := none
  replacement : Option (FinancingLaw.PriorDebt) := none
  criteria : Option (Bool × Bool × Bool × Bool) := none
  market : Option (FinancingLaw.Market) := none
  cooperative : Option (FinancingLaw.Cooperative) := none
  disaster : Option (FinancingLaw.RecoverHousing) := none
  veteranDate : Option (FinancingLaw.Veteran) := none
  stateLimit : Option (FinancingLaw.VeteranCapacity) := none
  refund : Option (FinancingLaw.Rollover) := none
  veterans : Option (FinancingLaw.StateVeteran) := none
  ledger : Option (FinancingLaw.Administrative) := none
  sale : Option FinancingLaw.Selling := none
  deriving Repr, FromJson, ToJson

structure HousingBondAnswer where
  mortgageClass : Option Alt.Purpose
  cure : Option (Bool)
  payback : Option (Bool)
  building : Option (Bool)
  owner : Option (Bool)
  vintage : Option (Nat)
  table : Option (FinancingLaw.PriceReport)
  purchase : Option (Bool)
  familyRatio : Option (FinancingLaw.Fraction)
  income : Option (FinancingLaw.IncomeReport)
  loanPool : Option (Bool)
  available : Option (Bool)
  contract : Option (Bool)
  designated : Option (Bool)
  cost : Option (Nat)
  upgrade : Option (Bool)
  work : Option (Bool × Bool)
  secondary : Option (Bool × Nat)
  receipt : Option (FinancingLaw.OfferTest)
  charge : Option Nat
  paid : Option Nat
  testing : Option (Nat)
  modified : Option (Int × Nat)
  indexing : Option (Nat × Nat)
  conveyance : Option (FinancingLaw.SpecialGain)
  disclosure : Option (Bool)
  feeList : Option (Nat)
  earnings : Option (Nat)
  margin : Option (Bool)
  replacement : Option (FinancingLaw.RefinanceTest)
  criteria : Option (Bool)
  market : Option (String)
  cooperative : Option (FinancingLaw.StockEffects)
  disaster : Option (FinancingLaw.DisasterEffect)
  veteranDate : Option (Bool)
  stateLimit : Option (FinancingLaw.Fraction)
  refund : Option (FinancingLaw.Fraction)
  veterans : Option (Bool)
  ledger : Option (Bool × Bool × Bool)
  bothTaxes : Option (Int × Int)
  recognized : Option Nat
  gain : Option Nat
  subsidyBase : Option Nat
  deriving Repr, DecidableEq, ToJson

def assessOwnerBonds (x : IssueHousing) : HousingBondAnswer :=
  let result := x.sale.bind fun y => (FinancingLaw.withInterest y).toOption
  let event := if let some s := x.sale then result.map (FinancingLaw.actualEvent s) else x.charge
  let debtIncome := if let some s := x.sale then result.map (FinancingLaw.beforeGain s) else x.modified
  let purpose := x.mortgageClass.map fun loan =>
    let general := x.cure.all FinancingLaw.canCure && x.margin.all (fun p =>
       p.veteranIssue == loan.veteran && FinancingLaw.spreadOK p == some true)
    let other := if loan.veteran then x.veterans.all (fun p => FinancingLaw.stateCheck p == some true)
       else x.loanPool.all FinancingLaw.candidatePool && x.available.all FinancingLaw.reservedForTarget &&
            x.payback.all FinancingLaw.meetRedemption
    if general && other then Issue.mortgageClass loan else Alt.Purpose.unqualified
  { mortgageClass := purpose
    cure := x.cure.map (FinancingLaw.canCure)
    payback := x.payback.map (FinancingLaw.meetRedemption)
    building := x.building.map (FinancingLaw.suitable)
    owner := x.owner.map (FinancingLaw.countsAsFirst)
    vintage := x.vintage.bind (FinancingLaw.chosenVersion)
    table := x.table.bind (FinancingLaw.published)
    purchase := x.purchase.map (FinancingLaw.meetsPrice)
    familyRatio := x.familyRatio.bind (FinancingLaw.housingRatio)
    income := x.income.bind (FinancingLaw.examineFamily)
    loanPool := x.loanPool.map (FinancingLaw.candidatePool)
    available := x.available.map (FinancingLaw.reservedForTarget)
    contract := x.contract.map (FinancingLaw.deedExceptions)
    designated := x.designated.bind (FinancingLaw.targeted)
    cost := x.cost.bind (FinancingLaw.price143)
    upgrade := x.upgrade.map (FinancingLaw.smallUpgrade)
    work := x.work.map (FinancingLaw.qualifiedRepairs)
    secondary := x.secondary.map (FinancingLaw.governmentCut)
    receipt := x.receipt.bind (FinancingLaw.offer)
    charge := event.bind FinancingLaw.subsidizedTax
    paid := (x.paid.orElse fun _ => event).map FinancingLaw.periods
    testing := x.testing.map (FinancingLaw.testingStamp)
    modified := debtIncome.map FinancingLaw.income143
    indexing := x.indexing.bind (FinancingLaw.indexed143)
    conveyance := x.conveyance.map (FinancingLaw.exceptionalSale)
    disclosure := x.disclosure.map (FinancingLaw.notification)
    feeList := x.feeList.map (FinancingLaw.effectivePayments)
    earnings := x.earnings.map (FinancingLaw.returnable)
    margin := x.margin.bind (FinancingLaw.spreadOK)
    replacement := x.replacement.map (FinancingLaw.replaceLoan)
    criteria := x.criteria.map (FinancingLaw.areaReview)
    market := x.market.bind (FinancingLaw.statisticalArea)
    cooperative := x.cooperative.bind (FinancingLaw.ownerShares)
    disaster := x.disaster.bind (FinancingLaw.disasterAid)
    veteranDate := x.veteranDate.bind (FinancingLaw.timelyVeteran)
    stateLimit := x.stateLimit.bind (FinancingLaw.veteranLimit)
    refund := x.refund.map (FinancingLaw.amountVeteran)
    veterans := x.veterans.bind (FinancingLaw.stateCheck)
    ledger := x.ledger.map (FinancingLaw.interpretation143)
    bothTaxes := result.map (fun t => portfolioTaxes t.owner)
    recognized := result.map (fun t => t.sale.federal.recognized)
    gain := event.map Issue.Event.specialBasisGain
    subsidyBase := event.map (fun a => a.debt.highestBalance) }

def applyAssessOwnerBonds (x : IssueHousing) := some (assessOwnerBonds x)
def ownerMortgage (coupon : Nat) : IssueHousing :=
  { sale := some (FinancingLaw.couponIncome coupon), receipt := some (FinancingLaw.exampleOffer false) }

def flatSale (income : Nat) : Issue.Event :=
  ⟨⟨⟨2021,1,5⟩,none,160000,true,true,false,80000⟩,⟨2025,9,3⟩,false,false,2000,income⟩

theorem recapture_rounding_and_gain_limit :
   (assessOwnerBonds {charge := some (flatSale 80024)}).charge = some 0 ∧
   (assessOwnerBonds {charge := some (flatSale 80025)}).charge = some 100 ∧
   (assessOwnerBonds {charge := some (flatSale 85000)}).charge = some 1000 := by decide +kernel

def financeHomeRows (x : IssueHousing) : TradeRows :=
  let v := assessOwnerBonds x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let event := x.charge
  let loan := (x.sale.map fun s => s.seller.loan).orElse fun _ => event.map Issue.Event.debt
  let weight (t : Option (Nat × Nat)) := fractionProjection t (fun z => (z.1,z.2))
  let offer := v.receipt
  let taxable := v.charge.isSome
  let gain := v.gain.getD 0

  List.flatten
    [[[ok (v.mortgageClass.any (fun z => z == .mortgage))],
      [ok (v.mortgageClass.any (fun z => z == .mortgage))],
      [ok (x.mortgageClass.any (fun z => z.ordinaryProceedsUsedForOwnerOccupancy))],
      [ok (x.mortgageClass.any (fun z => z.additionalProgramTestsAfterCures))],
      [ok (x.mortgageClass.any (fun z => !z.privateBusinessTests))],
      [ok (v.payback.any (fun z => z))],
      [ok (v.payback.any (fun z => z))],
      [ok (v.cure.any (fun z => z))],
      [ok (x.cure.any (fun z => z.goodFaithBeforeEachMortgage))],
      [ok (x.cure.any (fun z => Issue.percentAtLeast 95 z.passingAtExecution z.ownerProceeds))],
      [ok (x.cure.any (fun z => z.defectsCuredPromptlyAfterDiscovery))],
      [ok (v.cure.any (fun z => z))],
      [ok (x.cure.any (fun z => z.goodFaithInadvertentDespiteReasonableSteps))],
      [ok (x.cure.any (fun z => z.goodFaithInadvertentDespiteReasonableSteps))]],
     List.replicate 4 [ok (v.payback.any (fun z => z))],
     [[ok (v.mortgageClass.any (fun z => z == .veteranMortgage))],
      [ok (x.mortgageClass.any (fun z => Issue.percentAtLeast 95 z.qualifiedVeteranUse z.netProceeds))],
      [ok (x.mortgageClass.any (fun z => z.securedByState))],
      [ok (v.veterans.any (fun z => z))],
      [ok (x.mortgageClass.any (fun z => !z.privateBusinessTests))],
      [ok (v.cure.any (fun z => z))],
      [ok (v.building.any (fun z => z))],
      [ok (x.building.any (fun z => z.reasonablyExpectPrincipalUse))],
      [ok (x.building.any (fun z => z.issuerJurisdiction))],
      [ok (v.building.any (fun z => z))],
      [ok (v.loanPool.any (fun z => z))],
      [ok (v.owner.any (fun z => z))],
      [ok (x.owner.any (fun z => z.financedTarget))],
      [ok (x.owner.any (fun z => z.qualifiedImprovement || z.qualifiedRehabilitationLoan))],
      [ok (x.owner.any (fun z => z.qualifyingDeedAndConstruction))],
      [ok (x.owner.any (fun z => z.issuedAfter20061220 && z.veteranTitle38 && !z.previouslyUsedVeteranException))],
      [ok (v.owner.any (fun z => z))],
      [ok (v.contract.any (fun z => z))],
      [ok (v.purchase.getD false || offer.any FinancingLaw.OfferTest.withinPrice)]],
     List.replicate 4 [cashProjection v.table (fun z => z.applicableArea), cashProjection offer (fun a => a.prices.applicableArea)],
     [[num v.vintage],
      [ok (v.purchase.getD false || offer.any FinancingLaw.OfferTest.withinPrice)],
      [ok (x.purchase.any (fun z => z.improvement))],
      [ok (v.income.any FinancingLaw.IncomeReport.passesOrdinary || offer.any FinancingLaw.OfferTest.withinIncome)],
      [cashProjection x.income (fun z => z.familyIncome)],
      [ok (v.income.any FinancingLaw.IncomeReport.passesOrdinary || offer.any FinancingLaw.OfferTest.withinIncome)],
      [ok (x.loanPool.any (fun z => 3*z.targetedDollarsExceedingIncomeLimit ≤ z.targetedDollars))],
      [ok (v.income.any (fun z => z.passesTargetRemainder))],
      [cashProjection x.income (fun z => z.data.areaIncome)],
      [cashProjection x.income (fun z => z.data.areaIncome)],
      [cashProjection x.income (fun z => z.data.statewideIncome)]],
     List.replicate 6 [ok (v.income.any (fun z => z.highCost))],
     List.replicate 8 [weight v.familyRatio],
     List.replicate 3 [ok (x.income.any (fun z => z.members ≤ 2))],
     [[ok (v.margin.any (fun z => z))],
      [ok (v.margin.any (fun z => z))],
      [ratioIf x.margin.isSome ((x.margin.map (fun z => z.effectiveAndIssueYieldPPM.1)).getD 0) 1000000],
      [ratioIf x.margin.isSome ((x.margin.map (fun z => z.effectiveAndIssueYieldPPM.2)).getD 0) 1000000],
      [ok (v.margin.any (fun z => z))],
      [cashProjection v.feeList (fun z => z)],
      [cashProjection v.feeList (fun z => z)],
      [cashProjection x.feeList (fun z => z.sellerPoints)],
      [cashProjection x.feeList (fun z => ((z.otherPersonReceiptsNotPoints-z.usualAcquisitionOutsideProgram) : Nat))],
      [cashProjection v.feeList (fun z => z)],
      [cashProjection x.feeList (fun z => z.expectedProfitRebate)],
      [cashProjection x.feeList (fun z => ((z.comparableFeesAndOrdinaryCharges.map (fun pair => (pair.1-pair.2 : Nat))).sum : Nat))],
      [cashProjection x.feeList (fun z => z.originationAndOtherPoints)]],
     List.replicate 7 [ok (x.margin.any (fun z => z.prescribedActuarialFHAIssuePriceAndMaturity))],
     [[cashProjection v.earnings (fun z => z)],
      [cashProjection v.earnings (fun z => z)],
      [cashProjection x.earnings (fun z => z.otherNonpurposeEarningsIncludingSignedDispositions)],
      [cashProjection x.earnings (fun z => z.earningsAtIssueYield)],
      [cashProjection x.earnings (fun z => z.incomeOnExcess)],
      [cashProjection x.margin (fun z => z.promptlyReturnedToMortgagors)],
      [cashProjection v.earnings (fun z => z)],
      [cashProjection v.earnings (fun z => z)],
      [cashProjection x.earnings (fun z => z.unusedMarginFixedAtYieldDetermination)]],
     List.replicate 3 [ok (x.margin.any (fun z => z.priorElectionToPayUS && FinancingLaw.rebateChoice z))],
     [[ok (v.ledger.any (fun z => z.1))],
      [ok (v.ledger.any (fun z => z.2.1))],
      [ok (v.available.any (fun z => z))],
      [ok (v.available.any (fun z => z))],
      [ok (v.replacement.any (fun z => z != .prohibited))],
      [ok (v.replacement.any (fun z => z != .prohibited))],
      [ok (x.replacement.any (fun z => z.qualifyingConstructionOrTemporaryBridgeReplacement))],
      [ok (x.replacement.any (fun z => z.qualifyingConstructionOrTemporaryBridgeReplacement))],
      [ok (x.replacement.any (fun z => z.permittedReplacementForQualifiedRehabilitation))],
      [ok (v.replacement.any (fun z => z != .prohibited))],
      [ok (v.contract.any (fun z => z))],
      [ok (x.contract.any (fun z => z.principalHomeOnLandPossessedUnderSellerFinancedContract))],
      [cashProjection x.contract (fun z => z.familyIncome)],
      [ok (v.contract.any (fun z => z))],
      [ok (v.contract.any (fun z => z))],
      [ok (x.contract.any (fun z => z.noTitleUntilFullyPaid))],
      [ok (x.contract.any (fun z => z.forfeitureOnlyRemedy))],
      [ok (x.loanPool.any (fun z => z.allAssumptionsBoundByTestsIncludingIncome))]],
     List.replicate 3 [ok (v.designated.any (fun z => z))],
     [[num (x.designated.map (fun z => z.incomesUpTo80PctOfStateMedian))],
      [num (x.designated.map (fun z => z.incomesUpTo80PctOfStateMedian))]],
     List.replicate 3 [ok (x.designated.any (fun z => z.designatedByStateAsChronic && z.treasuryApproved && z.hudApproved))],
     List.replicate 5 [ok (v.criteria.any (fun z => z))],
     [[ok (v.ledger.any (fun z => z.2.2))],
      [ok (v.ledger.any (fun z => z.2.2))]],
     List.replicate 6 [traceIf v.market.isSome (v.market.getD "")],
     [[cashProjection v.cost (fun z => z), cashProjection offer (fun q => q.acquisitionCost)],
      [cashProjection x.cost (fun z => z.1.includedOrdinaryReasonableClosingAndFinancing)],
      [cashProjection x.cost (fun z => z.1.includedFamilyWork)],
      [cashProjection x.cost (fun z => z.1.includedLandOwnedTwoYearsBeforeConstruction)],
      [ok (x.cost.any (fun z => z.1.qualifiesUnderDeedProvision))],
      [cashProjection x.cost (fun z => z.1.additionalQualifiedRehabExpense)]],
     List.replicate 3 [ok (v.upgrade.any (fun z => z))],
     List.replicate 3 [ok (v.work.any (fun z => z.2))],
     [[ok (x.work.any (fun z => z.firstOccupantFinancedWorkOrAcquisition))],
      [ok (v.work.any (fun z => z.1))],
      [ok (x.work.any (fun z => z.yearsFirstUseToWork ≥ 20))],
      [ok (x.work.any (fun z => 2*z.retainedExternal ≥ z.externalWalls))],
      [ok (x.work.any (fun z => 2*z.retainedExternal ≥ z.externalWalls))],
      [ok (x.work.any (fun z => 4*z.retainedTotal ≥ 3*z.externalWalls))],
      [ok (x.work.any (fun z => 4*z.retainedFrame ≥ 3*z.internalFrame))],
      [cashProjection x.work (fun z => z.expense)],
      [cashProjection x.work (fun z => z.basisOnLaterOfCompletionOrAcquisition)],
      [ok (x.margin.any (fun z => z.prescribedActuarialFHAIssuePriceAndMaturity))],
      [ok (v.building.any (fun z => z))],
      [ok (x.building.any (fun z => z.ownerOccupiesUnit))],
      [ok (x.building.any (fun z => z.fiveFullYearsBeforeMortgage))],
      [ok (v.building.any (fun z => z))]],
     List.replicate 3 [cashProjection v.cooperative (fun z => z.attributedUnitAndDebt)],
     [[ok (v.cooperative.any (fun z => z.combineForH))],
      [ok (x.cooperative.any (fun z => z.corporation216b1EntitlesShareholderByStock))],
      [ok (v.cooperative.any (fun z => z.treatAsRentalHousing))],
      [ok (v.cooperative.any (fun z => z.treatAsRentalHousing))],
      [ok (v.cooperative.any (fun z => z.applyResidentialBondRules))],
      [ok (v.cooperative.any (fun z => z.applyResidentialBondRules))]],
     List.replicate 7 [ok (x.cooperative.any (fun z => z.bindsEveryShareToAdjustedPriceImprovementAndEquityCap && z.bindsNetSurplusToPermittedUsesAndNoDirectBenefitToHolders))],
     List.replicate 4 [ok (v.cooperative.any (fun z => z.irrevocableElectionAndNo216DuringProjectIncludingSuccessor))],
     [[cashProjection v.secondary (fun z => z.2)],
      [cashProjection v.secondary (fun z => z.2)],
      [ok (x.secondary.any (fun z => z.1.nineYearsResaleToQualifiedBuyerAndBelowFullGainIndex))],
      [ok (x.secondary.any (fun z => z.1.deferredOrReducedInterestPlusPublicAppreciationShare))],
      [ok (x.secondary.any (fun z => !z.1.financedThroughExemptPrivateBond))]],
     List.replicate 4 [ok (v.disaster.any (fun z => z.targetPriceAndIncomeWithoutFirstOwnerRule))],
     List.replicate 7 [ok (v.replacement.any (fun z => z == .allow12MonthsFMVNoFirstOwner))],
     List.replicate 4 [ok (v.disaster.any (fun z => z.oneTenPercentAndNoFirstOwnerRule))],
     List.replicate 4 [cashProjection v.disaster (fun z => z.rehabAggregateLimit)],
     [[ok (x.disaster.any (fun z => z.federallyDeclared))],
      [ok (v.disaster.any (fun z => z.revocationRequiresConsent))],
      [ok (v.disaster.any (fun z => z.revocationRequiresConsent))],
      [ok (v.veterans.any (fun z => z))],
      [ok (x.veterans.any (fun z => z.allMortgagorsQualifiedVeterans))],
      [ok (x.veterans.any (fun z => z.stateGeneralObligationAndPriorQualifiedVeteranIssueBefore19840622))],
      [ok (v.veterans.any (fun z => z))]],
     List.replicate 3 [weight v.stateLimit],
     List.replicate 5 [ok (x.stateLimit.any (fun z => z.alaskaOregonOrWisconsin))],
     List.replicate 5 [weight v.refund],
     [[ok (v.veteranDate.any (fun z => z))],
      [ok (x.veteranDate.any (fun z => z.servedActive))],
      [ok (v.veteranDate.any (fun z => z))],
      [weight v.refund]],
     List.replicate 3 [ok (x.refund.any (fun z => z.redeemedOregonPropertyTax407_435AtTermOfOneYearOrLess))],
     [[weight v.refund],
      [cashProjection v.charge (fun z => z)],
      [cashProjection v.charge (fun z => z)],
      [ratioIf taxable gain 2],
      [ok (x.charge.any (fun z => !Issue.required z))],
      [ok (x.charge.any (fun z => z.death))],
      [ok (x.charge.any (fun z => z.disposed.stamp > (ISO.afterMonths z.debt.testing 108).stamp))]],
     List.replicate 4 [ok (loan.any Issue.Debt.qualifiedBondOrCredit25Allowed)],
     [[ok (loan.any Issue.Debt.solelyHomeImprovement)],
      [cashProjection v.charge (fun z => z)],
      [cashProjection v.charge (fun z => z)],
      [ratioIf taxable (v.subsidyBase.getD 0) 16],
      [num v.paid],
      [num (v.modified.map (fun z => z.2))],
      [ratioIf taxable (v.subsidyBase.getD 0) 16],
      [num v.paid],
      [num v.paid],
      [num v.testing, day (loan.map Issue.Debt.testing)],
      [ok (loan.any Issue.Debt.qualifiedBondOrCredit25Allowed)],
      [ok (loan.any Issue.Debt.taxpayerLiable)],
      [num (v.modified.map (fun z => z.2))],
      [cashProjection v.modified (fun z => z.1)],
      [cashProjection v.modified (fun z => z.1)],
      [cashProjection loan (fun a => a.qualifyingIndexed)],
      [val taxable 5000],
      [num (v.modified.map (fun z => z.2))]],
     List.replicate 4 [weight v.indexing],
     [[cashProjection v.modified (fun z => z.1)],
      [cashProjection x.sale (fun z => z.interest.interest)],
      [cashProjection v.recognized (fun z => z)],
      [cashProjection v.gain (fun z => z)],
      [ok v.conveyance.isSome],
      [ok v.conveyance.isSome],
      [ok (v.disclosure.any (fun z => z))],
      [ok (x.disclosure.any (fun z => z.writtenAtSettlementPotentialRecapture))],
      [ok (x.disclosure.any (fun z => z.deliveredWrittenOrdinal ≤ z.ordinalDebtProvided+90))],
      [ok (x.disclosure.any (fun z => z.listsSubsidyAndAllFamilySizesNineYears))],
      [ok (x.disclosure.any (fun z => z.listsSubsidyAndAllFamilySizesNineYears))],
      [traceIf taxable "Carry unchanged basis after recapture"],
      [ok (x.conveyance.any (fun z => z.jointInterestsAndJointlyLiable && !z.regulatoryJointException))],
      [ok (v.conveyance.any (fun z => z == .carryPositionToTransferee))],
      [checkIf x.conveyance.isSome "Determine liability under joint-interest rules"]]]

def mortgageRevenueCalcRule (k : String) (x : IssueHousing) : Option (Resolution HousingBondAnswer) := do
  guard (["US:143"].contains k)
  let r ← applyAssessOwnerBonds x
  return .onlyWhen true r r

theorem mortgageRevenueCalc_exact (k : String) (x : IssueHousing) (r : HousingBondAnswer) :
    resolve (mortgageRevenueCalcRule k) x = some r ↔ permits (mortgageRevenueCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MortgageRevenueQuestion where
  | financeHome (facts : IssueHousing)
  deriving Repr, ToJson, FromJson

def mortgageRevenuePlan : MortgageRevenueQuestion → Plan TradeEffect
  | .financeHome x => ⟨"US:143",financeHomeRows x⟩

abbrev mortgageRevenueRule := readPlan mortgageRevenuePlan
theorem mortgageRevenue_cases (k : String) (x : MortgageRevenueQuestion) (v : Judgments TradeEffect) :
    resolve (mortgageRevenueRule k) x = some v ↔ permits (mortgageRevenueRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
