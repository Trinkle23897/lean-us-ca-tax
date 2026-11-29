import TaxLaw.OutboundExchange

namespace TaxLaw.Reorg
open Lean SourceReading

structure Captive where
  qualifyingInsurerInControlledGroup : Bool
  majorPurposeAvoidance : Bool
  affiliatePremiaBeforeWeights : Nat
  premiaBeforeWeights : Nat
  maximalPremiumRiskMeasureBP : Nat
  /-- Group five-year averages and formula exclude prior inclusions. -/
  annualAveragePremium : Nat
  annualAverageIncome : Nat
  distributableShareCurrentEP : Nat
  currentNet : Nat
  grossInvestmentOutsideGroup : Nat
  grossExGroup : Nat
  netPremiumWrittenThisYear : Nat
  amountFTBIncludes : Nat
  previouslyIncludedNotYetDistributed : Nat
  laterPaidOut : Nat
  deriving Repr, ToJson, FromJson

def captive (x : Captive) :=
  2*x.affiliatePremiaBeforeWeights > x.premiaBeforeWeights || x.maximalPremiumRiskMeasureBP > 5000

def maximumInclusion (x : Captive) :=
  let investment := DRD.ratio x.grossInvestmentOutsideGroup x.grossExGroup x.currentNet
  let upper := if captive x then 40 else 15
  if x.qualifyingInsurerInControlledGroup && x.majorPurposeAvoidance &&
     100*x.annualAveragePremium ≤ upper*x.annualAverageIncome
  then min x.distributableShareCurrentEP (investment-x.netPremiumWrittenThisYear) else 0

def permittedAmounts (x : Captive) := x.affiliatePremiaBeforeWeights ≤ x.premiaBeforeWeights &&
  x.annualAverageIncome > 0 && x.maximalPremiumRiskMeasureBP ≤ 10000 && x.grossExGroup > 0 &&
  x.grossInvestmentOutsideGroup ≤ x.grossExGroup && x.amountFTBIncludes ≤ maximumInclusion x

structure CaptiveResult where
  predominantlyCaptive : Bool
  maximumThisYear : Nat
  deemedDividendBefore24410 : Nat
  nextDistributionExcluded : Nat
  nextDistributionLeft : Nat
  unusedPriorInclusion : Nat
  deriving DecidableEq, Repr, ToJson

def insurance (x : Captive) :=
  let credit := x.previouslyIncludedNotYetDistributed+x.amountFTBIncludes
  CaptiveResult.mk (captive x) (maximumInclusion x) x.amountFTBIncludes
    (min x.laterPaidOut credit) (x.laterPaidOut-credit) (credit-x.laterPaidOut)

def captiveMembers : Article "CA:24455" := ⟨direct permittedAmounts insurance⟩

theorem distribution_first (x : Captive) :
    let r := insurance x
    r.nextDistributionLeft+r.nextDistributionExcluded = x.laterPaidOut ∧
    r.unusedPriorInclusion+r.nextDistributionExcluded =
      x.previouslyIncludedNotYetDistributed+x.amountFTBIncludes ∧
    (r.nextDistributionLeft > 0 → r.unusedPriorInclusion = 0) := by
  simp only [insurance]; omega

def dueInsurer (x : Captive) : Except String CaptiveResult := do
  if !permittedAmounts x then throw "Review premium measures, annual statement and actual administrative decision"
  return insurance x

def captiveCase (related amount : Nat) : Captive :=
  ⟨true,true,related,100000,0,30000,100000,90000,100000,90000,100000,30000,amount,10000,45000⟩

structure CoveredInsurer where
  applicableDateAndTransaction : Bool
  protectedForm : Bool
  movesAppreciatedTaxableProperty : Bool
  ftbOrTribunalRelief : Bool
  activeInsurerBusinessOrInsuranceSubsidiary : Bool
  property367a3BOnJan12015 : Bool
  ownershipOrUseNoLongerEligible : Bool
  firstReportingFailureAndFTBRequiresRecognition : Bool
  stillOwnedWithReasonableCauseNoWillfulNeglect : Bool
  gain : Nat
  realizedOnLaterEvent : Nat

inductive InsurerEffect where
  | excepted | immediate (amount : Nat) | openDeferral (held : Nat)
  | includeAtReportingFailure (gain : Nat) | dispositionYear (recognized : Nat)
  deriving DecidableEq

def insurerGain (u : CoveredInsurer) : InsurerEffect :=
  if !u.applicableDateAndTransaction || (u.protectedForm && !u.movesAppreciatedTaxableProperty) ||
      u.ftbOrTribunalRelief then .excepted
  else if !u.activeInsurerBusinessOrInsuranceSubsidiary || u.property367a3BOnJan12015 then .immediate u.gain
  else if u.firstReportingFailureAndFTBRequiresRecognition && !u.stillOwnedWithReasonableCauseNoWillfulNeglect then
    .includeAtReportingFailure u.gain
  else if u.ownershipOrUseNoLongerEligible then .dispositionYear (min u.gain u.realizedOnLaterEvent)
  else .openDeferral u.gain

inductive InsuranceEvent where
  | exchange (x : CoveredInsurer)
  | liquidation332 (toInsurer fromInsurer : Bool) (paid ep : Nat)

def transfers : Article "CA:24465" := ⟨direct (fun _ => true)
  (fun z : InsuranceEvent => match z with
    | .exchange x => Sum.inl (insurerGain x)
    | .liquidation332 a b n e => Sum.inr (!a,if b then min e n else 0))⟩

theorem disposition_cap (x : CoveredInsurer) (n : Nat) (d : insurerGain x = .dispositionYear n) :
    n ≤ x.gain ∧ n ≤ x.realizedOnLaterEvent := by
  unfold insurerGain at d; grind

structure TransferWater where
  formed : Nat
  federal501c12ButTaxableHere : Bool
  statutoryServicesDistrict : Bool
  assumesObligationToShareholdersForAllAssets : Bool
  titleToSubstantiallyAllVests : Nat
  restrictedReceiptsDuringPeriod : Nat
  duringPeriod : Nat

def specialWater (x : TransferWater) :=
  x.formed < 19770926 && x.federal501c12ButTaxableHere && x.statutoryServicesDistrict &&
  x.assumesObligationToShareholdersForAllAssets && x.titleToSubstantiallyAllVests ≤ 20080101 &&
  100*x.restrictedReceiptsDuringPeriod ≥ 85*x.duringPeriod

def mutualWater : Article "CA:24473" := ⟨direct specialWater (fun _ => (0 : Nat))⟩

end TaxLaw.Reorg
