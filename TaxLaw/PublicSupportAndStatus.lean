import TaxLaw.MarketEntries
import TaxLaw.TestingPublicSupport
import TaxLaw.PrivateFoundationCharters
import TaxLaw.ContinuingPrivateStatus
import TaxLaw.EligibilityOfBenefitPlans
import TaxLaw.GroundsForExclusion
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure StatusLedger where
  business : Option EntityIncomeLaw.ConductingProfits := none
  loss : Option EntityIncomeLaw.LobbyLoss := none
  groupPlan : Option EntityIncomeLaw.BenefitPlan := none
  worker : Option EntityIncomeLaw.CoveredWorker := none
  early : Option (Bool × Nat) := none
  notice : Option EntityIncomeLaw.SocialNotice := none
  giving : Option EntityIncomeLaw.DonorShares := none
  termination : Option TaxExempt.Termination := none
  benefitsAndInterest : Option (Nat × Nat × Nat) := none
  governing : Option EntityIncomeLaw.CharterCase := none
  annual : Option TaxExempt.SupportPeriod := none
  receipt : Option EntityIncomeLaw.SupportItem := none
  sponsor : Option EntityIncomeLaw.Supported := none
  status : Option EntityIncomeLaw.PrivateStatus := none
  deriving Repr, FromJson, ToJson

structure NonprofitStatusReport where
  federalFeeder : Option Bool
  stateFeeder : Option Bool
  welfareBar : Option Bool
  planUS : Option EntityIncomeLaw.PlanObligations
  planState : Option EntityIncomeLaw.PlanObligations
  excludeWorker : Option Bool
  noticeCutoff : Option Nat
  steps : Option EntityIncomeLaw.Timetable
  substantial : Option Bool
  exited : Option TaxExempt.Exit
  requirements : Option EntityIncomeLaw.ConditionsOfCharter
  stateRequirements : Option EntityIncomeLaw.ConditionsOfCharter
  annualResult : Option TaxExempt.PublicFinding
  supports : Option Bool
  funding : Option EntityIncomeLaw.SupportCharacter
  stateFunding : Option EntityIncomeLaw.SupportCharacter
  continuing : Option (Bool × Option Nat)
  deriving Repr, DecidableEq, ToJson

def checkNonprofitStatus (x : StatusLedger) : NonprofitStatusReport :=
  let exitFacts := x.termination.map fun t =>
    { t with recordedBenefit := (x.benefitsAndInterest.map fun a => a.1+a.2.1+a.2.2).getD t.recordedBenefit }
  let publicTest := x.annual.bind EntityIncomeLaw.normallySupported
  let supports := x.sponsor.map EntityIncomeLaw.qualifiesBySupport
  let past := x.status.bind fun t => do
    guard (x.annual.isNone || publicTest.isSome)
    let pass := (publicTest.map TaxExempt.PublicFinding.qualifies509a2).getD t.normalSupport509a2
    return EntityIncomeLaw.foundationHistory {t with normalSupport509a2 := pass, supporting509a3 := supports.getD t.supporting509a3 }
  { federalFeeder := x.business.map (EntityIncomeLaw.feeder false)
    stateFeeder := x.business.map (EntityIncomeLaw.feeder true)
    welfareBar := x.loss.map (EntityIncomeLaw.politicalBar)
    planUS := x.groupPlan.map (EntityIncomeLaw.benefits false)
    planState := x.groupPlan.map (EntityIncomeLaw.benefits true)
    excludeWorker := x.worker.map (EntityIncomeLaw.mayExclude)
    noticeCutoff := x.early.map (EntityIncomeLaw.benefitNotice)
    steps := x.notice.map (EntityIncomeLaw.civicTimetable)
    substantial := x.giving.map (EntityIncomeLaw.continuingDonor)
    exited := exitFacts.bind EntityIncomeLaw.federalExit
    requirements := x.governing.map (EntityIncomeLaw.checkCharter false)
    stateRequirements := x.governing.map (EntityIncomeLaw.checkCharter true)
    annualResult := publicTest
    supports := supports
    funding := x.receipt.map (EntityIncomeLaw.incomeKind false)
    stateFunding := x.receipt.map (EntityIncomeLaw.incomeKind true)
    continuing := past }

def applyCheckNonprofitStatus (x : StatusLedger) := some (checkNonprofitStatus x)
def exemptLedger (n : Nat) (split : Bool) : StatusLedger :=
  { business := some ⟨[⟨true,true⟩],true,true,false,false,false,false⟩,
    loss := some ⟨true,false,true,false⟩, groupPlan := some (EntityIncomeLaw.vebaNotice 350000),
    notice := some (EntityIncomeLaw.noticeOn 65), governing := some EntityIncomeLaw.disputedCharter,
    termination := some (TaxExempt.foundationTransfer n), annual := some (TaxExempt.activityReceipts split),
    status := some ⟨true,false,false,false,false,false,none,false⟩ }

theorem receipts_grouping_changes_foundation :
    (checkNonprofitStatus (exemptLedger 60 false)).continuing = some (true,none) ∧
    (checkNonprofitStatus (exemptLedger 60 true)).continuing = some (false,none) := by decide +kernel

def operatingProfitsRows (x : StatusLedger) : TradeRows :=
  let v := checkNonprofitStatus x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.federalFeeder.any (fun z => z))],
   [ok (x.business.any (fun z => EntityIncomeLaw.exemptOperation z))],
   [ok (x.business.any (fun z => z.rentsExcludedHere512b3Or23732))],
   [ok (x.business.any (fun z => z.substantiallyAllWorkUncompensated))],
   [ok (x.business.any (fun z => z.sellsGoodsSubstantiallyAllContributed))]]

def lostCharityRows (x : StatusLedger) : TradeRows :=
  let v := checkNonprofitStatus x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.welfareBar.any (fun z => z))],
   [ok (x.loss.any (fun z => z.onceExemptOrDeterminedExemptClass3))],
   [ok (v.welfareBar.any (fun z => z))],
   [ok (x.loss.any (fun z => z.ceasedClass3ForLobbying))],
   [ok (x.loss.any (fun z => z.ceasedClass3ForIntervention))],
   [ok (v.welfareBar.any (fun z => z))],
   [checkIf x.loss.isSome "Check successor and related organization rules"],
   [ok (x.loss.any (fun z => z.disqualified501h5ImmediatelyBeforeFirstLoss))]]

def welfarePlanRows (x : StatusLedger) : TradeRows :=
  let v := checkNonprofitStatus x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let classTest (p : EntityIncomeLaw.BenefitClass → Bool) := ok (x.groupPlan.any fun q => q.allClassesAfterAnyGrouping.all p)

  List.flatten
    [[[ok (v.planUS.any (fun z => z.discriminationPrecludesExemption))],
      [ok (x.groupPlan.any (fun z => z.acceptedCollectiveAgreementAndGoodFaith))],
      [ok (v.planUS.any (fun z => z.discriminationPrecludesExemption))],
      [classTest EntityIncomeLaw.BenefitClass.classificationApprovedBySecretaryWith414q],
      [classTest EntityIncomeLaw.benefitsPass],
      [classTest (fun z => z.onlyObjectionUniformRelationToTotalBasicOrRegularCompensation && z.lifeDisabilitySeveranceOrSupplementalUnemployment)],
      [ok (v.excludeWorker.any (fun z => z))],
      [ok (x.worker.any (fun z => z.serviceYears < 3))],
      [ok (x.worker.any (fun z => z.age < 21))],
      [ok (x.worker.any (fun z => z.seasonalOrLessThanHalfTime))],
      [ok (x.worker.any (fun z => z.excludedUnderBargainedBenefitsOfUnit))],
      [ok (x.worker.any (fun z => z.nonresidentAlien && z.employerUSSourceEarnedIncome == 0))],
      [classTest (fun z => z.otherChapterNondiscriminationTest.isSome)],
      [ok (v.planUS.any (fun z => z.mayTestPlansTogether))],
      [checkIf x.groupPlan.isSome "Apply 414(q) and 414(s) with aggregated employers"],
      [checkIf x.groupPlan.isSome "Apply 414(q) and 414(s) with aggregated employers"],
      [classTest (fun z => z.testedUnder79d || z.greatest414sCompensation ≤ 350000)]],
     List.replicate 3 [ok (v.planUS.any (fun z => z.noticeRuleSatisfied))],
     [[num v.noticeCutoff]]]

def socialApplicationRows (x : StatusLedger) : TradeRows :=
  let v := checkNonprofitStatus x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[num (v.steps.bind EntityIncomeLaw.Timetable.lastNotificationDay), ok (v.steps.any EntityIncomeLaw.Timetable.timelyRequiredNotice)],
   [ok (x.notice.any (fun z => z.prescribedManner))],
   [ok (x.notice.any (fun z => z.identityAddressTIN))],
   [ok (x.notice.any (fun z => z.dateAndState))],
   [ok (x.notice.any (fun z => z.statementOfPurpose))],
   [num (v.steps.bind EntityIncomeLaw.Timetable.acknowledgeBy)],
   [num (x.notice.map (fun z => z.daysGrantedForReasonableCause))],
   [ok (v.steps.any (fun z => z.reasonableUserFeeRequired))],
   [ok (v.steps.any (fun z => z.mayIssueDeterminationAndRequestTreatedAsApplication6104))]]

def foundationTerminationRows (x : StatusLedger) : TradeRows :=
  let v := checkNonprofitStatus x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.exited.any (fun z => z.endedFederal))],
   [ok (x.termination.any (fun z => z.voluntarilyNotifiedIRS))],
   [ok (x.termination.any (fun z => z.excessWillfulActionChapter42))],
   [ok (x.termination.any (fun z => z.imposedBySecretaryNotice))],
   [cashProjection v.exited (fun z => z.outstandingUS)],
   [ok (v.exited.any (fun z => z.automaticFederal))],
   [ok (x.termination.any (fun z => TaxExempt.distributed false z))],
   [ok (x.termination.any (fun z => z.public509a123FromYearStartMonths ≥ 60))],
   [ok (x.termination.any (fun z => z.advanceAndAfterSatisfactoryProof))],
   [ok (x.termination.any (fun z => z.advanceAndAfterSatisfactoryProof))],
   [checkIf x.termination.isSome "Verify years actually qualified if sixty-month operation fails"],
   [ok (x.status.any (fun z => z.transferredBetweenFoundationsInReorganizationOrAdjustment))],
   [cashProjection v.exited (fun z => z.section507c)],
   [cashProjection (x.benefitsAndInterest.map (fun z => z.1+z.2.1+z.2.2) |>.orElse fun _ => x.termination.map TaxExempt.Termination.recordedBenefit) (fun z => z)],
   [cashProjection x.termination (fun z => max z.netFirstDay z.netLastDay)],
   [cashProjection (x.benefitsAndInterest.map (fun z => z.1+z.2.1+z.2.2) |>.orElse fun _ => x.termination.map TaxExempt.Termination.recordedBenefit) (fun z => z)],
   [cashProjection x.benefitsAndInterest (fun z => z.1)],
   [cashProjection x.benefitsAndInterest (fun z => z.2.1)],
   [cashProjection x.benefitsAndInterest (fun z => z.2.2)],
   [ok (v.substantial.any (fun z => z))],
   [ok (v.substantial.any (fun z => z))],
   [cashProjection x.giving (fun z => z.valuedGiftsAndBequests)],
   [checkIf x.giving.isSome "Treat pre-1969 gifts to existing foundation as received on cutoff date"],
   [cashProjection x.giving (fun z => z.spouseGiftsAndBequests)],
   [ok (v.substantial.any (fun z => z))],
   [ok (v.substantial.any (fun z => !z))],
   [ok (x.giving.any (fun z => z.yearsSinceLastGiftByAnyRelatedPersonIncludingSelf ≥ 10))],
   [ok (x.giving.any (fun z => z.yearsWithoutSuchManager ≥ 10))],
   [ok (x.giving.any (fun z => z.secretaryDeterminesInsignificantWithAppreciation))],
   [ok (x.giving.any (fun z => z.secretaryDeterminesInsignificantWithAppreciation))],
   [checkIf x.giving.isSome "Include related persons within 4946"],
   [checkIf x.termination.isSome "Verify adjusted asset valuation dates under 507(e) and tax timing"],
   [cashProjection x.termination (fun z => max z.netFirstDay z.netLastDay)],
   [checkIf x.termination.isSome "Verify adjusted asset valuation dates under 507(e) and tax timing"],
   [cashProjection x.termination (fun z => z.amountAbated)],
   [ok (x.termination.any (fun z => TaxExempt.distributed false z))],
   [ok (x.termination.any (fun z => z.correctiveActionCertified))]]

def charitableInstrumentRows (x : StatusLedger) : TradeRows :=
  let v := checkNonprofitStatus x
  let ok (b : Bool) := traceIf b "Applicable"
  let n (p : EntityIncomeLaw.RecognitionNotices → Bool) := ok (x.governing.any fun z => p z.notices)

  List.flatten
    [List.replicate 3 [ok (v.requirements.any (fun z => z.cannotUse501c3Under508a))],
     [[ok (v.requirements.any (fun z => z.presumedPrivate))],
      [n (EntityIncomeLaw.waiver false)],
      [n EntityIncomeLaw.RecognitionNotices.churchIntegratedAuxiliaryOrAssociation],
      [n (fun z => !z.privateFoundation && z.normalAnnualGross ≤ 5000)]],
     List.replicate 3 [n EntityIncomeLaw.RecognitionNotices.exceptedByRegulation],
     [[ok (v.requirements.any (fun z => z.coveredGiftOrBequestBarred))],
      [ok (x.governing.any (fun z => z.after507aNotice))],
      [ok (x.governing.any (fun z => z.substantialContributorDuringOrAfterActionYear))],
      [ok (v.requirements.any (fun z => z.coveredGiftOrBequestBarred))],
      [ok (x.governing.any (fun z => z.trust4947 || z.notices.privateFoundation))],
      [ok (x.governing.any (fun z => !z.exemptionForPeriodEstablishedUnder501c3Or23701d))],
      [ok (x.governing.any (fun z => z.entireUnpaidTaxAbatedUnder507g))],
      [ok (v.requirements.any (fun z => z.termsPreventEntityExemption))],
      [ok (x.governing.any (fun z => z.instrument.requiresDistributionAvoiding4942))],
      [ok (x.governing.any (fun z => z.instrument.barsSelfDealing4941 && z.instrument.barsExcessHoldings4943 && z.instrument.barsJeopardizingInvestments4944 && z.instrument.barsTaxableExpenditures4945))],
      [ok (x.governing.any (fun z => z.instrument.yearBeganBefore1972))],
      [ok (x.governing.any (fun z => z.instrument.necessaryProceedingBegunBefore1972))],
      [ok (x.governing.any (fun z => z.instrument.pendingAfter1971OrPostOrderInstrumentStillPreventsCompliance))],
      [ok (v.requirements.any (fun z => z.mustDiscloseIntendedOrActualDAFsAndOperation))]]]

def publicCharityRows (x : StatusLedger) : TradeRows :=
  let v := checkNonprofitStatus x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let amount := match v.funding with | some (.support a) | some (.grossInvestment a) => some a | _ => none
  let source := match x.receipt with | some (.giftGrantContributionOrFee _) => 0 | some (.nonUnrelatedFunctionGross _) => 1 | some (.unrelatedNet ..) => 2 | some (.interestDividendRentRoyalty ..) | some (.securitiesLoanOrSimilar ..) => 3 | some (.dedicatedTaxRevenues _) => 4 | some (.governmentFacilitiesOrServices ..) => 5 | _ => 6
  let item (i : Nat) := val (amount.isSome && i == source) (amount.getD 0)

  List.flatten
    [[[ok (v.continuing.any (fun z => z.1))],
      [ok (x.status.any (fun z => z.special170b1AExceptSevenOrEight))],
      [ok (v.annualResult.any (fun z => z.qualifies509a2))],
      [centProjection v.annualResult (fun z => z.currentPeriod.publicCents)],
      [cashProjection x.annual (fun z => z.current.eligibleGiftsAndMembership)],
      [centProjection x.annual (fun z => TaxExempt.creditedCents z.current-100*z.current.eligibleGiftsAndMembership)],
      [checkIf x.annual.isSome "Apply disqualified-source exclusions to support"],
      [centProjection v.annualResult (fun z => z.currentPeriod.investmentAndUnrelatedCents)],
      [cashProjection x.annual (fun z => z.current.grossInvestment)],
      [cashProjection x.annual (fun z => ((z.current.unrelatedTaxableForTest-z.current.tax511OnThatIncome) : Nat))],
      [ok (v.supports.any (fun z => z))],
      [ok (x.sponsor.any (fun z => z.alwaysExclusivelyAidsOneOrMoreSpecifiedEligibleOrganizations))],
      [ok (v.supports.any (fun z => z))],
      [ok (x.sponsor.any (fun z => z.connectionByControlOrSupervision))],
      [ok (x.sponsor.any (fun z => z.connectionThroughSharedControlOrSupervision))],
      [ok (x.sponsor.any (fun z => z.connectionThroughOperation))],
      [ok (x.sponsor.any (fun z => z.prohibitedDisqualifiedControl))],
      [ok (x.status.any (fun z => z.exclusivelyTestsPublicSafety))],
      [checkIf x.sponsor.isSome "Include qualifying 501(c)(4) to (6) organizations"],
      [ok (v.continuing.any (fun z => z.1))],
      [num (v.continuing.bind Prod.snd)],
      [centProjection v.annualResult (fun z => z.currentPeriod.totalCents)],
      [item 0],
      [item 1],
      [item 2],
      [item 3],
      [item 4],
      [item 5],
      [ok (v.funding == some .excluded)],
      [item 3],
      [ok (v.supports.any (fun z => z))],
      [ok (x.sponsor.any (fun z => z.providesInformationToEach))],
      [ok (x.sponsor.any (fun z => z.foreignSupportedOrganization))],
      [ok (x.sponsor.any (fun z => z.foreignConnectionExistedAtEnactment))],
      [ok (v.supports.any (fun z => z))],
      [ok (x.sponsor.any (fun z => z.connectionByControlOrSupervision))],
      [ok (x.sponsor.any (fun z => z.connectionThroughOperation))],
      [ok (x.sponsor.any (fun z => EntityIncomeLaw.disqualifiedGift z))],
      [ok (x.sponsor.any (fun z => EntityIncomeLaw.disqualifiedGift z))],
      [ok (x.sponsor.any (fun z => z.acceptedGiftFromControllerOtherThanParagraph1_2or4))],
      [ok (x.sponsor.any (fun z => z.acceptedGiftFromSuchFamilyOr35PercentEntity))],
      [ok (x.sponsor.any (fun z => z.acceptedGiftFromSuchFamilyOr35PercentEntity))]],
     List.replicate 3 [ok (x.sponsor.any (fun z => z.alwaysExclusivelyAidsOneOrMoreSpecifiedEligibleOrganizations))]]

def exemptStatusCalcRule (k : String) (x : StatusLedger) : Option (Resolution NonprofitStatusReport) := do
  guard (["US:502","US:504","US:505","US:506","US:507","US:508","US:509"].contains k)
  let r ← applyCheckNonprofitStatus x
  return .onlyWhen true r r

theorem exemptStatusCalc_exact (k : String) (x : StatusLedger) (r : NonprofitStatusReport) :
    resolve (exemptStatusCalcRule k) x = some r ↔ permits (exemptStatusCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ExemptStatusQuestion where
  | operatingProfits (facts : StatusLedger)
  | lostCharity (facts : StatusLedger)
  | welfarePlan (facts : StatusLedger)
  | socialApplication (facts : StatusLedger)
  | foundationTermination (facts : StatusLedger)
  | charitableInstrument (facts : StatusLedger)
  | publicCharity (facts : StatusLedger)
  deriving Repr, ToJson, FromJson

def exemptStatusPlan : ExemptStatusQuestion → Plan TradeEffect
  | .operatingProfits x => ⟨"US:502",operatingProfitsRows x⟩
  | .lostCharity x => ⟨"US:504",lostCharityRows x⟩
  | .welfarePlan x => ⟨"US:505",welfarePlanRows x⟩
  | .socialApplication x => ⟨"US:506",socialApplicationRows x⟩
  | .foundationTermination x => ⟨"US:507",foundationTerminationRows x⟩
  | .charitableInstrument x => ⟨"US:508",charitableInstrumentRows x⟩
  | .publicCharity x => ⟨"US:509",publicCharityRows x⟩

abbrev exemptStatusRule := readPlan exemptStatusPlan
theorem exemptStatus_cases (k : String) (x : ExemptStatusQuestion) (v : Judgments TradeEffect) :
    resolve (exemptStatusRule k) x = some v ↔ permits (exemptStatusRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
