import TaxLaw.MarketEntries
import TaxLaw.BorrowedMunicipals

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive PaymentGate where
  | latestInstallment | spentEarly | stages | termination | relief | taxingUnit | rolledIssue
  deriving Repr, DecidableEq, ToJson, FromJson

def classOfInvestment : BondLaw.Underlier → Nat
  | .security165 => 1 | .obligation => 2 | .annuity => 3 | .investmentType => 4
  | .exemptBond .. => 5 | .familyRental .. => 6 | .prepaidGasSupply .. => 7 | .other => 8

structure ArbitrageFacts where
  yieldRule : Option (BondLaw.Property) := none
  geography : Option (BondLaw.ServiceArea) := none
  localGas : Option (BondLaw.Delivery) := none
  supply : Option (List BondLaw.Supply) := none
  hold : Option (BondLaw.TimeToUse) := none
  residual : Option (Issue.Arbitrage × Nat × Bool) := none
  property : Option (BondLaw.Proceeds) := none
  fund : Option (BondLaw.FundYear) := none
  excess : Option (Int × Int × Nat) := none
  payment : Option (BondLaw.Installment) := none
  shortSeries : Option (BondLaw.ShortSeries) := none
  spentEarly : Option (BondLaw.Spending) := none
  deficit : Option (BondLaw.Anticipated) := none
  building : Option (BondLaw.Construction) := none
  stages : Option (BondLaw.Milestones) := none
  split : Option (BondLaw.SplitBuild) := none
  terminate : Option (BondLaw.Termination) := none
  semiannual : Option (BondLaw.HalfYear) := none
  relief : Option (BondLaw.Failure) := none
  publicSmall : Option (BondLaw.TaxingUnit) := none
  rolled : Option (BondLaw.RenewPublic) := none
  issue : Option BondLaw.PrivateCase := none
  wholePaymentTest : Option PaymentGate := none
  deriving Repr, FromJson, ToJson

structure ArbitrageResults where
  yieldRule : Option (Bool)
  geography : Option (Bool)
  localGas : Option (Nat)
  supply : Option (Bool)
  hold : Option (Bool)
  residual : Option Bool
  property : Option (Nat × Bool × Nat)
  fund : Option (Int)
  excess : Option (Nat × Nat)
  payment : Option (Bool)
  shortSeries : Option (Bool)
  spentEarly : Option (Bool)
  deficit : Option (Nat)
  building : Option (Nat × Bool)
  stages : Option (Bool)
  split : Option (Bool × Nat × Bool)
  terminate : Option (Nat × Bool)
  semiannual : Option (Nat × Bool)
  relief : Option (Nat × Bool × Bool × Bool)
  publicSmall : Option (Bool)
  rolled : Option (Bool)
  issuerDecision : Option MunicipalHolder
  complete : Option Bool
  deriving Repr, DecidableEq, ToJson

def computeYieldRestriction (x : ArbitrageFacts) : ArbitrageResults :=
  let complete := x.wholePaymentTest.bind fun a => match a with
    | .latestInstallment => x.payment.map BondLaw.payment148
    | .spentEarly => x.spentEarly.map BondLaw.earlyUse
    | .stages => x.stages.bind BondLaw.constructionRelief
    | .termination => x.terminate.map fun q => (BondLaw.terminate q).2
    | .relief => x.relief.map fun q => (BondLaw.relief q).2.2.1
    | .taxingUnit => x.publicSmall.map BondLaw.publicRebate
    | .rolledIssue => x.rolled.map BondLaw.rolledUnit
  let fix (a : Issue.Arbitrage) : Option Issue.Arbitrage := do
    guard (x.wholePaymentTest.isNone || complete.isSome)
    return {a with paymentCompliantOrExcepted := complete.getD a.paymentCompliantOrExcepted}
  let onIssue := x.issue.bind fun q => do
    let investment ← fix q.investment
    financeInterest { q with investment := investment }
  let params := x.residual.orElse fun _ => x.issue.map (fun q => (q.investment,q.activity.proceeds,false))
  { yieldRule := x.yieldRule.map (BondLaw.higherUse)
    geography := x.geography.map (BondLaw.service)
    localGas := x.localGas.map (BondLaw.electricity)
    supply := x.supply.map (BondLaw.supplyContract)
    hold := x.hold.map (BondLaw.interim)
    residual := params.bind (fun a => (fix a.1).map (fun u => Issue.arbitrage u a.2.1 a.2.2))
    property := x.property.map (BondLaw.nonpurpose)
    fund := x.fund.map (BondLaw.nonPurposeEarnings)
    excess := x.excess.map (BondLaw.rebates)
    payment := x.payment.map (BondLaw.payment148)
    shortSeries := x.shortSeries.map (BondLaw.aggregateSeries)
    spentEarly := x.spentEarly.map (BondLaw.earlyUse)
    deficit := x.deficit.bind (BondLaw.deficitDay)
    building := x.building.map (BondLaw.eligibleConstruction)
    stages := x.stages.bind (BondLaw.constructionRelief)
    split := x.split.map (BondLaw.separatePortion)
    terminate := x.terminate.map (BondLaw.terminate)
    semiannual := x.semiannual.bind (BondLaw.penaltyInstead)
    relief := x.relief.map (BondLaw.relief)
    publicSmall := x.publicSmall.map (BondLaw.publicRebate)
    rolled := x.rolled.map (BondLaw.rolledUnit)
    issuerDecision := onIssue
    complete := complete }

def applyComputeYieldRestriction (x : ArbitrageFacts) := some (computeYieldRestriction x)
def constructionBond (spent : Option Nat) : ArbitrageFacts :=
  { stages := some (BondLaw.finishProject spent), wholePaymentTest := some .stages,
    residual := some (⟨0,false,0,false⟩,1000000,false) }

theorem retainage_needs_third_year :
   (computeYieldRestriction (constructionBond none)).residual = none ∧
   (computeYieldRestriction (constructionBond (some 99))).residual = some true ∧
   (computeYieldRestriction (constructionBond (some 100))).residual = some false := by decide +kernel

def arbitragePaymentsRows (x : ArbitrageFacts) : TradeRows :=
  let v := computeYieldRestriction x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let issue := x.residual.orElse fun _ => x.issue.map (fun q => (q.investment,q.activity.proceeds,false))
  let stage (pct : Nat) (whenAt : BondLaw.Milestones → BondLaw.SpendingDate) := centProjection x.stages (fun q => BondLaw.shortfall pct (whenAt q))
  let concept (n : Nat) := ok (x.yieldRule.any (fun z => classOfInvestment z.investment == n))
  let amount (p : BondLaw.Supply → Nat) := num (x.supply.map fun z => (z.map p).sum)
  let submitted := x.payment

  List.flatten
    [[[ok (v.residual.any (fun z => z))],
      [ok (v.yieldRule.any (fun z => z))],
      [ok (v.yieldRule.any (fun z => z))],
      [ok (x.yieldRule.any (fun z => z.intentionallyAcquiredOrReplaced))],
      [ok (x.yieldRule.any (fun z => BondLaw.investmentType z))],
      [ok (x.yieldRule.any (fun z => z.materiallyHigherDuringTermBasedOnIssuePrice))],
      [ok (x.yieldRule.any (fun z => BondLaw.investmentType z))],
      [concept 1],
      [concept 2],
      [concept 3],
      [concept 4],
      [concept 6],
      [concept 5],
      [concept 5],
      [ok (v.supply.any (fun z => z))],
      [ok (v.supply.any (fun z => z))],
      [amount BondLaw.Supply.sumDuringFivePriorCalendarYears],
      [amount BondLaw.Supply.transportation]],
     List.replicate 3 [num (v.localGas.map (fun z => z))],
     List.replicate 4 [amount BondLaw.Supply.incrementalContractQuantity],
     [[amount BondLaw.Supply.sumDuringFivePriorCalendarYears],
      [amount BondLaw.Supply.increaseSupportedByEvidenceApprovedBySecretary],
      [amount BondLaw.Supply.permittedContractQuantity],
      [amount BondLaw.Supply.amountHeldAtIssue],
      [amount BondLaw.Supply.rightsToAcquireNotAlreadyCounted],
      [amount BondLaw.Supply.amountHeldAtIssue],
      [ok (v.supply.any (fun z => z))],
      [amount BondLaw.Supply.permittedContractQuantity],
      [amount BondLaw.Supply.transportation],
      [ok (v.supply.any (fun z => z))],
      [ok (v.geography.any (fun z => z))]],
     List.replicate 3 [ok (x.geography.any (fun z => z.throughoutPriorFiveYearsNaturalGasTransmissionOrDistributionOrElectricDistribution))],
     [[ok (x.geography.any (fun z => z.contiguousCounty))],
      [ok (x.geography.any (fun z => z.stateOrFederallyRecognized))]],
     List.replicate 3 [ok (v.hold.any (fun z => z))],
     List.replicate 4 [num (x.hold.map (fun z => z.months))],
     [[cashProjection issue (fun z => z.1.reserveFund)],
      [cashProjection issue (fun z => z.1.reserveFund)]],
     List.replicate 3 [cashProjection issue (fun z => min (z.2.1/20) 100000)],
     [[ok (issue.any (fun z => !z.2.2) && v.residual.getD false)],
      [cashProjection v.excess (fun z => z.1)],
      [cashProjection v.excess (fun z => z.1)],
      [cashProjection x.excess (fun z => z.1)],
      [cashProjection x.excess (fun z => z.2.1)],
      [cashProjection x.excess (fun z => z.2.2)],
      [cashProjection v.excess (fun z => z.1)],
      [ok (v.payment.getD false), num (submitted.map BondLaw.byDate)],
      [cashProjection v.fund (fun z => z)],
      [cashProjection x.fund (fun z => z.gainLoss)],
      [ok (x.fund.any (fun z => BondLaw.ignoredDebtFund z))],
      [ok (x.fund.any (fun z => BondLaw.ignoredDebtFund z))],
      [ok (v.shortSeries.any (fun z => z))],
      [ok (v.spentEarly.any (fun z => z))],
      [cashProjection x.spentEarly (fun z => z.spentAfterSubtractingPrincipalBySixMonths)],
      [ok (x.spentEarly.any (fun z => z.rebatePaidOnRemainingNonexceptedAmounts))],
      [cashProjection x.spentEarly (fun z => z.grossLessExcludedAmounts)],
      [cashProjection x.spentEarly (fun z => z.spentAfterSubtractingPrincipalByOneYear)],
      [ok (x.spentEarly.any (fun z => z.allPublicOrCharityAndNoAnticipation))]],
     List.replicate 3 [num v.deficit],
     [[checkIf x.spentEarly.isSome "Remove principal repayments from expenditures"],
      [ok (v.stages.any (fun z => z))],
      [ok (v.stages.any (fun z => z))],
      [stage 10 BondLaw.Milestones.six],
      [stage 45 BondLaw.Milestones.twelve],
      [stage 75 BondLaw.Milestones.eighteen],
      [stage 100 BondLaw.Milestones.twentyFour],
      [ok (x.stages.any (fun z => z.onlyReasonableRetainage && BondLaw.shortfall 95 z.twentyFour == 0))],
      [ok (x.stages.any (fun z => z.onlyReasonableRetainage && BondLaw.shortfall 95 z.twentyFour == 0))],
      [centProjection (x.stages.bind BondLaw.Milestones.thirtySix?) (BondLaw.shortfall 100)],
      [ok (v.building.any (fun z => z.2))],
      [ok (v.building.any (fun z => z.2))],
      [ok (x.building.any (fun z => z.allBondsPublicCharityOrQualifyingOwnership))],
      [cashProjection x.building (fun z => z.qualifyingWork)],
      [ok (v.split.any (fun z => z.1))],
      [cashProjection x.building (fun z => z.qualifyingWork)],
      [ok (v.split.any (fun z => z.1))],
      [ok (v.split.any (fun z => z.1))],
      [cashProjection v.building (fun z => z.1)],
      [cashProjection v.building (fun z => z.1)],
      [cashProjection x.building (fun z => z.earningsNetOfGovernmentObligationsAndReserve)],
      [cashProjection x.building (fun z => z.timelyReserveAndReplacementEarningsIncludingEarningsOnEarnings)],
      [ok (x.building.any (fun z => z.timelyElectionLeavingReserveOut))],
      [centProjection v.semiannual (fun z => z.1)],
      [centProjection v.semiannual (fun z => z.1)],
      [ok (v.terminate.any (fun z => z.2))],
      [centProjection v.terminate (fun z => z.1)],
      [ok (x.terminate.any (fun z => z.restrictedYieldOrNoninvestmentExemptBond))],
      [ok (x.terminate.any (fun z => z.unusedRedeemedAtFirstCall))]],
     List.replicate 6 [num (x.terminate.bind BondLaw.Termination.specialElectionOnIdentifiedFunds?)],
     [[cashProjection v.relief (fun z => z.1)],
      [cashProjection v.relief (fun z => z.1)],
      [cashProjection x.relief (fun z => z.underpaymentInterest6621)],
      [cashProjection x.relief (fun z => z.partWaivedBySecretary)]],
     List.replicate 4 [num (v.split.map (fun z => z.2.1))],
     [[checkIf x.stages.isSome "Exclude debt principal payments"],
      [ok (x.split.any (fun z => z.refundPortion))],
      [ok (x.split.any (fun z => z.refundPortion))],
      [ok (v.semiannual.any (fun z => z.2))],
      [traceIf x.semiannual.isSome "Elections irrevocable"],
      [ok (v.relief.any (fun z => z.2.2.2))],
      [ok (x.fund.any (fun z => z.qualifiedConstructionSpendingComplete))],
      [ok (v.publicSmall.any (fun z => z))],
      [ok (x.publicSmall.any (fun z => z.generalTaxingPowers))],
      [ok (x.publicSmall.any (fun z => !z.anyPrivateActivity))],
      [cashProjection x.publicSmall (fun z => z.ownOrEntirelyIncludedLocalGovernmentUse)]],
     List.replicate 5 [cashProjection x.publicSmall (fun z => z.expectedAggregatedIssuesIncludingAvoidanceAndSubordinate)],
     [[cashProjection x.publicSmall (fun z => z.qualifyingCurrentRefundedPrincipal)],
      [ok (x.publicSmall.any (fun z => z.subordinateOrOnBehalfOfTaxingUnit))]],
     List.replicate 3 [cashProjection x.publicSmall (fun z => z.proportionalIrrevocableAllocationBeforeIssue)],
     [[ok (v.rolled.any (fun z => z))],
      [cashProjection x.rolled (fun z => z.issue.face)],
      [ok (v.rolled.any (fun z => z))],
      [ok (x.rolled.any (fun z => z.averageMaturityNoLater))],
      [ok (x.rolled.any (fun z => z.latestWithinThirtyOfOriginal))],
      [ok (x.rolled.any (fun z => z.bothOriginalAndRefundedAverageAtMostThreeYears))]],
     List.replicate 5 [ok (v.rolled.any (fun z => z))],
     [[cashProjection x.publicSmall (fun z => BondLaw.publicThreshold z)],
      [cashProjection v.excess (fun z => z.2)],
      [ok (v.property.any (fun z => z.2.1))],
      [ok (v.property.any (fun z => z.2.1))],
      [ok (x.property.any (fun z => z.acquiredInvestmentPropertyUsingGrossProceeds))],
      [ok (x.property.any (fun z => !z.carriesOutGovernmentPurpose))],
      [cashProjection v.property (fun z => z.1)],
      [cashProjection x.property (fun z => z.receiptsFromInvestmentIncludingPrincipal)],
      [cashProjection x.property (fun z => z.additionsForDebtService)],
      [cashProjection v.relief (fun z => z.1)],
      [ok (x.relief.any (fun z => z.noPrivateOtherThanCharity))],
      [ok (x.relief.any (fun z => !z.willfulNeglect))],
      [cashProjection v.relief (fun z => z.1)],
      [cashProjection v.relief (fun z => z.1)],
      [cashProjection x.relief (fun z => z.underpaymentInterest6621)],
      [cashProjection x.relief (fun z => z.partWaivedBySecretary)],
      [cashProjection v.property (fun z => z.2.2)],
      [checkIf x.property.isSome "Verify issue price, yield and applicable regulations"],
      [checkIf x.property.isSome "Verify issue price, yield and applicable regulations"]]]

def arbitrageReviewCalcRule (k : String) (x : ArbitrageFacts) : Option (Resolution ArbitrageResults) := do
  guard (["US:148"].contains k)
  let r ← applyComputeYieldRestriction x
  return .onlyWhen true r r

theorem arbitrageReviewCalc_exact (k : String) (x : ArbitrageFacts) (r : ArbitrageResults) :
    resolve (arbitrageReviewCalcRule k) x = some r ↔ permits (arbitrageReviewCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ArbitrageReviewQuestion where
  | arbitragePayments (facts : ArbitrageFacts)
  deriving Repr, ToJson, FromJson

def arbitrageReviewPlan : ArbitrageReviewQuestion → Plan TradeEffect
  | .arbitragePayments x => ⟨"US:148",arbitragePaymentsRows x⟩

abbrev arbitrageReviewRule := readPlan arbitrageReviewPlan
theorem arbitrageReview_cases (k : String) (x : ArbitrageReviewQuestion) (v : Judgments TradeEffect) :
    resolve (arbitrageReviewRule k) x = some v ↔ permits (arbitrageReviewRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
