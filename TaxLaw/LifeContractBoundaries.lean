import TaxLaw.MarketEntries
import TaxLaw.DistributionsBeforeChange
import TaxLaw.IncreasingDeathBenefit
import TaxLaw.InsuranceRatesAtIssue

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive PolicyRider where
  | guaranteed | accidental | family | disability | designated | other | none
  deriving Repr, DecidableEq, ToJson, FromJson

structure PolicyIssueRates where
  guaranteeBps : Nat := 0
  publishedRates : Option DefinitionLaw.RateBook := none
  nondecreasingPremiumCount : Nat := 0
  existing1983Plan : Bool := false
  maturityAge : Nat := 100
  endowment : Nat := 0
  leastDeath : Nat := 0
  ordinaryCost : Nat := 0
  statedInContract : Bool := false
  tableStates : Nat := 0
  yearsFromTableChange : Option Nat := none
  inadequateExperience : Bool := false
  increasePreventsSpreadDecline : Bool := false
  reserveAtAllTimes : Bool := false
  burialFixed : Bool := false
  combinedInitial : Nat := 0
  maximumBenefit : Nat := 0
  annualIncrease : Nat := 0
  priorDeath : Nat := 0
  deriving Repr, ToJson, FromJson

structure ContractChange where
  benefitCut : Bool := false
  linkedDistribution : Bool := false
  deemedAnticipatory : Bool := false
  cashPaid : Nat := 0
  surrenderPrior : Nat := 0
  premiumsPrior : Nat := 0
  cashTestApplies : Bool := false
  unpaidPremiums : Bool := false
  daysToRestore : Option Nat := none
  survivingLivesBelowMinimum : Bool := false
  unreflected : Bool := false
  material : Bool := false
  minimumSupportOrEarnings : Bool := false
  qualifiedCOLA : Bool := false
  deriving Repr, ToJson, FromJson

structure PolicyReview where
  prior : Conform.Policy
  snapshot : Conform.Snapshot
  rates : PolicyIssueRates := {}
  change : ContractChange := {}
  rider : PolicyRider := .none
  unprefundedCharge : Nat := 0
  refundPrincipal : Nat := 0
  refundDays : Nat := 0
  interestReturned : Nat := 0
  withRequiredInterest : Bool := false
  gptComplianceRefund : Bool := false
  mecComplianceRefund : Bool := false
  paymentToPreventLapse : Nat := 0
  lapseCost : Nat := 0
  endingCash : Nat := 0
  initialOwnerAggregateMEC : Nat := 0
  annualPaymentsDue : Nat := 0
  isVariablePolicy : Bool := false
  churchEmployeeDeathArrangement : Bool := false
  localEndowment : Bool := false
  netGrowth : Int := 0
  netSurrender : Nat := 0
  actualDeath : Nat := 0
  uniformCharge : Nat := 0
  mortalityCharge : Option Nat := none
  currentPremiumsNet : Nat := 0
  accumulatedPriorIncome : Nat := 0
  firstFailed : Bool := false
  distributionInOrAfterFailureYear : Bool := false
  inAnticipationIncludingTwoYears : Bool := false
  deriving Repr, ToJson, FromJson

def qualifiedTwentyPay (s : PolicyIssueRates) :=
  s.nondecreasingPremiumCount ≥ 20 && s.existing1983Plan
def qualifyingBurial (s : PolicyIssueRates) :=
  DefinitionLaw.exceptionBurial
    ⟨s.combinedInitial,s.maximumBenefit,s.priorDeath,s.burialFixed,s.burialFixed,s.annualIncrease,0,false⟩
def rateBook7702 (x : PolicyReview) : Option DefinitionLaw.RateBook := do
  let r ← x.rates.publishedRates
  guard (r.issueYear == x.prior.enteredYYYYMMDD/10000 && (DefinitionLaw.rateFor r).isSome)
  return r
def rate7702 (x : PolicyReview) : Option Nat :=
  if x.prior.enteredYYYYMMDD < 20210101 then some 400
  else (rateBook7702 x).bind DefinitionLaw.rateFor
def minimumRate7702 (x : PolicyReview) :=
  (rate7702 x).map (min (if x.prior.enteredYYYYMMDD < 20210101 && qualifiedTwentyPay x.rates then 300 else 400))

def protectedPremiums (x : PolicyReview) :=
  Conform.refundedForGPT x.refundPrincipal x.interestReturned x.refundDays x.withRequiredInterest
def smallMECAllowance (x : PolicyReview) :=
  let add := DefinitionLaw.adjustmentSeven ⟨x.initialOwnerAggregateMEC,x.rates.nondecreasingPremiumCount,0⟩
  add*min 7 x.annualPaymentsDue

-- Snapshot premiums include prior §72 and regulatory adjustments, but not
-- the separately supplied current refund, lapse payment or rider adjustment.
def policyObservation (x : PolicyReview) : Conform.Snapshot :=
  let s := x.snapshot
  let refund := (protectedPremiums x).1
  let unqualified := if x.rider == .other then x.unprefundedCharge else 0
  let preliminary := s.adjustedPremiumsPaid-unqualified-(if x.gptComplianceRefund then refund else 0)
  let lapse := if preliminary > max s.guidelineSingle s.sumGuidelineLevel then
    Conform.preventionPremium x.paymentToPreventLapse x.lapseCost x.endingCash else 0
  {s with
    adjustedPremiumsPaid := preliminary-lapse
    mecPaid := s.mecPaid-(if x.mecComplianceRefund then refund else 0)
    sevenNetLevelDue := s.sevenNetLevelDue+smallMECAllowance x}

def testedContract (x : PolicyReview) : Conform.Policy :=
  {x.prior with
    recognizedUnderLocalLaw := x.prior.recognizedUnderLocalLaw || x.localEndowment || x.churchEmployeeDeathArrangement
    snapshots := x.prior.snapshots ++ [policyObservation x]}

def recaptureLimit (x : PolicyReview) :=
  let t := x.change
  let s := x.snapshot
  let excess := t.surrenderPrior - (100*s.deathBenefit/Conform.corridor s.age)
  if !t.unreflected || !t.benefitCut || s.contractYear == 0 || s.contractYear > 15 then 0
  else if s.contractYear > 5 then excess
  else if t.cashTestApplies then t.surrenderPrior-s.netSinglePremium
  else max excess (t.premiumsPrior - max s.guidelineSingle s.sumGuidelineLevel)

structure ContractTreatment where
  tests : Conform.TestedPolicy
  accumulationBps : Option Nat
  singlePremiumBps : Option Nat
  maturityAge : Nat
  endowmentAssumed : Nat
  distributionUnder72 : Nat
  refundInterest : Nat
  failureIncome : Nat
  deathExcess101 : Option Nat
  recomputeSevenPay : Bool
  restartSevenPay : Bool
  mecDistribution : Bool
  deriving Repr, DecidableEq, ToJson

def contractTreatment (x : PolicyReview) : ContractTreatment :=
  let t := x.change
  let s := x.snapshot
  let i := x.rates
  let q := testedContract x
  let b := Conform.policyResults q
  let bad := q.recognizedUnderLocalLaw && !b.qualifies
  let limit := minimumRate7702 x
  let recapture := if t.linkedDistribution || t.deemedAnticipatory then
    min t.cashPaid (recaptureLimit x) else 0
  let interest := if x.gptComplianceRefund || x.mecComplianceRefund then (protectedPremiums x).2 else 0
  let taxable := if bad then
    Conform.incomeOnFailure x.netGrowth x.uniformCharge x.mortalityCharge x.currentPremiumsNet
      x.accumulatedPriorIncome x.firstFailed else 0
  ⟨b,limit.map (max i.guaranteeBps),(rate7702 x).map (fun r => max i.guaranteeBps (200+min r 400)),
    max 95 (min 100 i.maturityAge),min i.endowment i.leastDeath,recapture,interest,taxable,
    if bad then some (Conform.failureDeath x.actualDeath x.netSurrender) else none,
    t.survivingLivesBelowMinimum || Conform.recomputeMEC s.contractYear t.benefitCut t.unpaidPremiums t.daysToRestore,
    Conform.restartMEC t.unreflected t.material t.minimumSupportOrEarnings t.qualifiedCOLA,
    b.modifiedEndowment && (q.receivedForMEC || x.distributionInOrAfterFailureYear ||
      x.inAnticipationIncludingTwoYears)⟩

def insuranceContract (x : PolicyReview) : Option ContractTreatment := do
  guard (Conform.viable (testedContract x) && x.annualPaymentsDue ≤ x.snapshot.contractYear)
  return contractTreatment x

def nearCorridor : PolicyReview :=
  {prior := {Conform.examplePolicy 215000 111000 with snapshots := []},
    snapshot := ⟨45,6,100000,90000,111000,150000,120000,215000,111000,110000⟩,
    mecComplianceRefund := true,refundPrincipal := 1000,interestReturned := 20,
    withRequiredInterest := true,refundDays := 60}

theorem refunded_seven_pay :
    !(contractTreatment nearCorridor).tests.modifiedEndowment ∧
    (contractTreatment nearCorridor).refundInterest = 20 ∧
    (contractTreatment {nearCorridor with refundDays := 61}).tests.modifiedEndowment := by decide +kernel

def statutoryLifeRows (x : PolicyReview) : TradeRows :=
  let v := contractTreatment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let b := v.tests
  let p := testedContract x
  let s := policyObservation x
  let t := x.change
  let i := x.rates
  let qr := x.rider != .other && x.rider != .none
  let altered := t.unreflected && t.benefitCut && s.contractYear ≤ 15
  let early := altered && s.contractYear ≤ 5
  let cv := early && t.cashTestApplies
  let gpt := early && !t.cashTestApplies
  let corridor := Conform.corridor s.age
  let cashOver := t.surrenderPrior-(100*s.deathBenefit/corridor)
  let modern := p.enteredYYYYMMDD ≥ 20210101
  let bad := v.deathExcess101.isSome
  let single := max s.guidelineSingle s.sumGuidelineLevel
  let ref := (protectedPremiums x).1
  let burial := qualifyingBurial i
  let book := rateBook7702 x
  let changes := book.bind DefinitionLaw.adjustment
  let valuation := changes.map Prod.snd
  let federal := if changes.isSome then book.map DefinitionLaw.federalAvg else none

  List.flatten
    [[[ok b.qualifies],
      [ok b.cashValueRoute],
      [ok b.premiumAndCorridor],
      [ok b.premiumAndCorridor],
      [ok b.cashValueRoute],
      [num v.accumulationBps],
      [num v.accumulationBps],
      [checkIf b.cashValueRoute "Net single premium and qualified benefits"],
      [checkIf b.cashValueRoute "Net single premium and qualified benefits"],
      [num (minimumRate7702 x)],
      [countIf true 400],
      [num (rate7702 x)]],
     List.replicate 3 [val true single],
     [[val true s.guidelineSingle],
      [val true s.sumGuidelineLevel],
      [val true s.guidelineSingle],
      [val x.mortalityCharge.isSome (x.mortalityCharge.getD 0)],
      [val x.mortalityCharge.isSome (x.mortalityCharge.getD 0)],
      [val i.statedInContract i.ordinaryCost],
      [num v.singlePremiumBps],
      [countIf (!t.unreflected) p.enteredYYYYMMDD],
      [val (!i.statedInContract) 0],
      [checkIf i.inadequateExperience "Comparable experience"],
      [num ((rate7702 x).map (fun k => 200+min 400 k))],
      [val true s.sumGuidelineLevel]],
     List.replicate 3 [countIf true corridor, ratioIf true (s.cashSurrender*corridor : Nat) 100],
     [[val true i.leastDeath],
      [val true i.leastDeath],
      [countIf true v.maturityAge],
      [countIf true v.maturityAge],
      [val true v.endowmentAssumed],
      [ok i.increasePreventsSpreadDecline],
      [ok i.increasePreventsSpreadDecline],
      [ok (i.increasePreventsSpreadDecline && i.reserveAtAllTimes)],
      [ok burial],
      [ok (i.combinedInitial ≤ 5000 && i.maximumBenefit ≤ 25000)],
      [val burial i.annualIncrease],
      [ok i.burialFixed],
      [val i.burialFixed i.combinedInitial],
      [val true s.adjustedPremiumsPaid],
      [val true s.adjustedPremiumsPaid],
      [val x.gptComplianceRefund ref],
      [val x.gptComplianceRefund v.refundInterest],
      [val true s.cashSurrender],
      [val true x.netSurrender],
      [val true s.deathBenefit],
      [val true v.endowmentAssumed],
      [ok qr],
      [ok (x.rider == .guaranteed)],
      [ok (x.rider == .accidental)],
      [ok (x.rider == .family)],
      [ok (x.rider == .disability)],
      [ok (x.rider == .designated)],
      [ok qr],
      [ok (x.rider == .other)],
      [ok (x.rider == .other)],
      [val (x.rider == .other) x.unprefundedCharge],
      [val (x.paymentToPreventLapse > 0) (Conform.preventionPremium x.paymentToPreventLapse x.lapseCost x.endingCash)],
      [ok t.unreflected],
      [ok altered],
      [ok t.benefitCut],
      [ok altered],
      [val t.linkedDistribution t.cashPaid],
      [val altered v.distributionUnder72],
      [val early (recaptureLimit x)],
      [val cv (recaptureLimit x)],
      [val cv t.surrenderPrior],
      [val cv s.netSinglePremium],
      [val gpt (recaptureLimit x)],
      [val gpt (t.premiumsPrior-single)],
      [val gpt cashOver],
      [val (altered && !early) cashOver],
      [val t.deemedAnticipatory v.distributionUnder72]],
     List.replicate 4 [ok p.waiverGrantedForReasonableErrorAndRemedialSteps],
     [[countIf x.isVariablePolicy 12],
      [ok (i.tableStates ≥ 26 || i.yearsFromTableChange.any (· < 3))],
      [num (rate7702 x)],
      [num (rate7702 x)],
      [num valuation],
      [num federal],
      [num valuation],
      [num federal],
      [num (changes.map (fun t => t.1+1))]],
     List.replicate 3 [countIf (modern && book.isSome && changes.isNone) 200],
     List.replicate 3 [val bad v.failureIncome],
     [[valueIf bad x.netGrowth],
      [val bad (min x.uniformCharge (x.mortalityCharge.getD x.uniformCharge))],
      [val bad x.currentPremiumsNet],
      [val (bad && x.firstFailed) x.accumulatedPriorIncome],
      [val bad (min x.uniformCharge (x.mortalityCharge.getD x.uniformCharge))],
      [val bad x.uniformCharge],
      [val (bad && x.mortalityCharge.isSome) (x.mortalityCharge.getD 0)],
      [val bad (v.deathExcess101.getD 0)],
      [traceIf bad "Insurance status retained"],
      [ok x.localEndowment],
      [ok (x.localEndowment && b.qualifies)],
      [countIf (qualifiedTwentyPay i && !modern) 300],
      [countIf (qualifiedTwentyPay i && !modern) 300],
      [ok (i.nondecreasingPremiumCount ≥ 20)],
      [ok i.existing1983Plan],
      [ok i.existing1983Plan]],
     List.replicate 8 [ok x.churchEmployeeDeathArrangement]]

def endowmentTestRows (x : PolicyReview) : TradeRows :=
  let v := contractTreatment x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let b := v.tests
  let p := testedContract x
  let s := policyObservation x
  let t := x.change
  let i := x.rates
  let ref := (protectedPremiums x).1

  List.flatten
    [[[ok b.modifiedEndowment],
      [ok b.modifiedEndowment],
      [ok (p.enteredYYYYMMDD ≥ 19880621)],
      [ok b.sevenPayExceeded],
      [ok p.receivedForMEC],
      [ok b.sevenPayExceeded]],
     List.replicate 3 [val true s.sevenNetLevelDue],
     [[ok v.recomputeSevenPay],
      [ok (t.unpaidPremiums && t.daysToRestore.any (· ≤ 90))]],
     List.replicate 3 [ok v.restartSevenPay],
     [[ok t.material],
      [ok t.minimumSupportOrEarnings],
      [ok t.qualifiedCOLA],
      [val true (smallMECAllowance x)],
      [ok (x.initialOwnerAggregateMEC ≤ 10000)],
      [ok (i.nondecreasingPremiumCount ≥ 7)],
      [val true (smallMECAllowance x)],
      [checkIf b.qualifies "Permitted collection cost adjustments"]],
     List.replicate 4 [ok t.survivingLivesBelowMinimum],
     [[ok v.mecDistribution],
      [ok (v.mecDistribution && x.distributionInOrAfterFailureYear)],
      [ok (v.mecDistribution && x.inAnticipationIncludingTwoYears)],
      [ok (v.mecDistribution && x.inAnticipationIncludingTwoYears)]],
     List.replicate 4 [val true s.mecPaid],
     [[val x.mecComplianceRefund ref],
      [val x.mecComplianceRefund v.refundInterest],
      [countIf true s.contractYear],
      [checkIf true "§7702 definitions"]]]

def lifeContractsCalcRule (k : String) (x : PolicyReview) : Option (Resolution ContractTreatment) := do
  guard (["US:7702","US:7702A"].contains k)
  let r ← insuranceContract x
  return .onlyWhen true r r

theorem lifeContractsCalc_exact (k : String) (x : PolicyReview) (r : ContractTreatment) :
    resolve (lifeContractsCalcRule k) x = some r ↔ permits (lifeContractsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive LifeContractsQuestion where
  | statutoryLife (facts : PolicyReview)
  | endowmentTest (facts : PolicyReview)
  deriving Repr, ToJson, FromJson

def lifeContractsPlan : LifeContractsQuestion → Plan TradeEffect
  | .statutoryLife x => ⟨"US:7702",statutoryLifeRows x⟩
  | .endowmentTest x => ⟨"US:7702A",endowmentTestRows x⟩

abbrev lifeContractsRule := readPlan lifeContractsPlan
theorem lifeContracts_cases (k : String) (x : LifeContractsQuestion) (v : Judgments TradeEffect) :
    resolve (lifeContractsRule k) x = some v ↔ permits (lifeContractsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
