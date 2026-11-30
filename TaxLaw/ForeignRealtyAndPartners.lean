import TaxLaw.MarketEntries
import TaxLaw.ElectionContinuityForS
import TaxLaw.ForeignIndividualLandSale
import TaxLaw.InterestsHeldThroughPartners
import TaxLaw.PropertyInterests

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive AssetFlow where
  | sold | partnershipSale | distribution | contribution | exchange | qieDistribution | wash | substitute | replacementDividend | domesticPassThrough | domesticRedemption | passThroughDistribution
  deriving Repr, DecidableEq, ToJson, FromJson
structure RealPensionTest where
  largestRightBP : Nat
  abroad : Bool
  stateFund : Bool
  employerFund : Bool
  reportsRegulated : Bool
  contributionPreference : Bool
  incomePreference : Bool
  qualifiedHolder : Bool
  wholeOwned : Bool
  deriving Repr, ToJson, FromJson

structure RealShareholderTest where
  foreignInvestor : Bool
  treatyTraded : Bool
  infoExchangeLP : Bool
  treatyREITRate : Bool
  withholdingPTPHolding : Bool
  designatedTransparent : Bool
  designatedDeduction : Bool
  records5 : Bool
  applies301Or302Or331 : Bool
  investorIsForeignPartnerWithMoreThan10 : Bool
  nyseNasdaqLPValueBP : Nat
  applicableInvestorsBP : Nat
  dispositionGains : Nat
  distributions : Nat
  dispositionLosses : Nat
  highestShareBP : Nat
  distributiveGain : Nat
  otherIncome : Nat
  deriving Repr, ToJson, FromJson

structure FIRPTAControl where
  ricCovered : Bool
  regularUS : Bool
  actualKnowledgeForeign : Bool
  higherTier : Bool
  listedHigher : Bool
  redeemableRIC : Bool
  domesticHigher : Bool
  sameInterestOrRelated : Bool
  gotDistribution : Bool
  peakForeignBP : Nat
  testedHolderPeakBP : Nat
  higherTierDomesticBP : Nat
  holderPeakYearBP : Nat
  daysBeforeExDate : Nat
  acquireOffsetFromEx : Int
  deriving Repr, ToJson, FromJson

structure AssetInterestEvent where
  interest : International.Interest
  kind : AssetFlow
  amount : Nat
  basis : Nat
  alreadyRecognized : Nat
  shareOfUSRPIProfit : Nat
  otherGains : Nat
  otherAllowedLosses : Nat
  amti : Nat
  company : Bool
  nonResident : Bool
  loss165Permitted : Bool
  transfereeSubject : Bool
  nonrecognitionWouldApply : Bool
  noBasisStepUp : Bool
  exceptionByRegulation : Bool
  treatyNondiscrimination : Bool
  ownersIncludingAbove5Waive : Bool
  conditionsSatisfiedElection : Bool
  validRevocation : Bool
  regulatory20 : Bool
  trustOwned : Bool
  regulatoryTransfer15 : Bool
  fund : Option FIRPTAControl
  qualified : Option RealShareholderTest
  pension : Option RealPensionTest
  deriving Repr, ToJson, FromJson

structure OffshoreAffidavit where
  statement : RealEstateLaw.SellerAffidavit
  nonUSRPHCCert : Bool
  cleansedCert : Bool
  agentAware : Bool
  sellerAgentForeignCorp : Bool
  requiredToNotify : Bool
  actuallyNotified : Bool
  sentToSubstitute : Bool
  qualifiedClosingPerson : Bool
  buyerAgent : Bool
  certifiesHolding : Bool
  agreementOrExemption : Bool
  priorLiabilitySatisfied : Bool
  certificateIssued : Bool
  tradedClass : Bool
  washTransaction : Bool
  compensationCents : Nat
  maximumTaxCents : Nat
  unpaidHoldingCents : Nat
  amountsHeldCents : Nat
  requestDate : Option California.Date
  price : Withheld.InterestSale
  deriving Repr, ToJson, FromJson

def pensionIsQualified (p : RealPensionTest) :=
  p.qualifiedHolder && p.abroad && (p.stateFund || p.employerFund) && p.largestRightBP ≤ 500 &&
    p.reportsRegulated && (p.contributionPreference || p.incomePreference)

def listedPartnershipK (p : RealShareholderTest) :=
  p.infoExchangeLP && p.nyseNasdaqLPValueBP > 5000

def satisfiesCIV (p : RealShareholderTest) :=
  p.treatyREITRate || p.withholdingPTPHolding || p.designatedTransparent || p.designatedDeduction

def satisfiesREITShareholder (p : RealShareholderTest) :=
  p.foreignInvestor && (p.treatyTraded || listedPartnershipK p) && satisfiesCIV p && p.records5

def additionalPartner897 (p : RealShareholderTest) :=
  if p.investorIsForeignPartnerWithMoreThan10 && satisfiesREITShareholder p then
    Withheld.cents (p.dispositionGains+p.distributions-p.dispositionLosses) p.highestShareBP-
      100*p.distributiveGain else 0

def fundDomesticPercent (c : FIRPTAControl) : Option Nat :=
  if c.higherTier then
    if c.listedHigher || c.redeemableRIC then some (if c.domesticHigher then 10000 else 0)
    else some c.higherTierDomesticBP
  else if c.actualKnowledgeForeign then some 0
  else if c.regularUS && c.testedHolderPeakBP < 500 then some 10000 else none

def triggeringTrade897 (p : FIRPTAControl) :=
  !p.gotDistribution && p.daysBeforeExDate > 0 && p.daysBeforeExDate ≤ 30 &&
   p.sameInterestOrRelated && p.acquireOffsetFromEx ≥ -30 && p.acquireOffsetFromEx ≤ 30

structure AssetInterestValue where
  transferredUSRPI : Bool
  foreignPerson : Bool
  domesticElection : Bool
  qualifiedInvestment : Bool
  domesticControl : Bool
  qualifiedShareholder : Bool
  gainCents : Nat
  lossCents : Nat
  reallocatedGainCents : Nat
  remainingOtherCents : Nat
  minimumTaxFloorCents : Nat
  eventWithholdingCents : Nat
  deriving Repr, DecidableEq, ToJson

def assessInterestEvent (a : AssetInterestEvent) : AssetInterestValue :=
  let real := a.interest
  let reit := real.isREIT
  let qie := reit || a.fund.any FIRPTAControl.ricCovered
  let qualified := reit && a.qualified.any satisfiesREITShareholder
  let percent := if qualified then (a.qualified.map RealShareholderTest.applicableInvestorsBP).getD 0 else 10000
  let controlled := qie && (a.fund.map (fun p => decide (p.peakForeignBP < 5000))).getD real.domesticControlQualifiedInvestment
  let usrpi := International.taxable897 { real with domesticControlQualifiedInvestment := controlled }
  let elected := a.company && a.treatyNondiscrimination && a.ownersIncludingAbove5Waive &&
    a.conditionsSatisfiedElection && !a.validRevocation
  let foreign := a.nonResident && !elected && !a.pension.any pensionIsQualified
  let gain := a.amount-a.basis
  let allowedLoss := if a.company || a.loss165Permitted then a.basis-a.amount else 0
  let preserve := a.exceptionByRegulation || (a.transfereeSubject &&
    (if a.kind == .distribution then a.noBasisStepUp else a.nonrecognitionWouldApply))
  let distributed := if !qie || !foreign || real.pensionOrQualifiedShareholderFullyExcepted then 0 else
    let small := a.fund.any (fun p => p.regularUS && p.holderPeakYearBP ≤ if reit then 1000 else 500)
    if small then 0 else Withheld.cents a.shareOfUSRPIProfit percent
  let sold := usrpi && foreign
  let soldCents := if sold then Withheld.cents gain percent else 0
  let specialRate := if a.regulatory20 then 20 else 21
  let (recognized,hold) := match a.kind with
    | .sold => (soldCents,0)
    | .partnershipSale =>
      (if foreign then 100*a.shareOfUSRPIProfit else 0,if a.regulatoryTransfer15 && foreign then 15*a.amount else 0)
    | .distribution =>
      let n := if preserve || !usrpi then 0 else
        if foreign && a.company then 100*gain else if controlled then
           Withheld.cents gain ((a.fund.map FIRPTAControl.peakForeignBP).getD 0) else 0
      (n,if foreign && a.company then (n*21+50)/100 else 0)
    | .contribution => (if sold && !a.exceptionByRegulation then 100*(gain-a.alreadyRecognized) else 0,0)
    | .exchange => (if preserve then 0 else soldCents,0)
    | .qieDistribution => (distributed,(distributed*specialRate+50)/100)
    | .wash => (if controlled && a.fund.any triggeringTrade897 then distributed else 0,0)
    | .substitute | .replacementDividend => (if controlled then distributed else 0,0)
    | .domesticPassThrough =>
      let n := if sold then a.shareOfUSRPIProfit else 0
      (100*n,n*specialRate)
    | .domesticRedemption => (soldCents, if sold then 15*a.amount else 0)
    | .passThroughDistribution => (if sold then 100*a.shareOfUSRPIProfit else 0,if sold then 15*a.amount else 0)
  let loss := if sold && (a.kind == .sold || (a.kind == .exchange && !preserve)) then
      Withheld.cents allowedLoss percent else 0
  let extra := if qualified then (a.qualified.map additionalPartner897).getD 0 else 0
  let floor := if foreign && !a.company then
      min (100*a.amti) (recognized+100*a.otherGains-loss-100*a.otherAllowedLosses) else 0
  ⟨usrpi && percent > 0,foreign,elected,qie,controlled,qualified,recognized,loss,extra,
    100*(a.qualified.map RealShareholderTest.otherIncome).getD 0-extra,floor,hold⟩

structure OffshoreAgentDue where
  notice : Bool
  exempt : Bool
  buyerCents : Nat
  excessCents : Nat
  agentCents : Nat
  response : Option California.Date
  deriving Repr, DecidableEq, ToJson

def sellerAgentBill (a : OffshoreAffidavit) : OffshoreAgentDue :=
  let delivered := !a.sentToSubstitute || (a.certifiesHolding && (a.qualifiedClosingPerson || a.buyerAgent))
  let record := a.statement
  let submitted := record.tinAndNonforeignStatusUnderPerjury || a.nonUSRPHCCert || a.cleansedCert
  let notice := a.requiredToNotify && submitted && (a.agentAware ||
    (record.tinAndNonforeignStatusUnderPerjury && a.sellerAgentForeignCorp))
  let reliable := submitted && delivered && !record.actualKnowledgeOfFalsity &&
    !record.noticeFromAgent && !record.requiredCopyNotSubmitted && !a.actuallyNotified
  let absolute := a.price.reliable1445bCertificateOrStockExemption || a.tradedClass ||
    a.washTransaction || (a.certificateIssued && a.agreementOrExemption && a.priorLiabilitySatisfied)
  let base := Withheld.due1445 { a.price with reliable1445bCertificateOrStockExemption := absolute }
  let required := if reliable then 0 else base
  ⟨notice,absolute || reliable,required,a.amountsHeldCents-required,
    if notice && !a.actuallyNotified then min base a.compensationCents else 0,
    a.requestDate.map (California.Statute.plusDays 90)⟩

structure RealtyFlowInputs where
  direct : Option RealEstateLaw.NonresidentSale := none
  event : Option AssetInterestEvent := none
  affidavit : Option OffshoreAffidavit := none
  partner : Option Withheld.Participation := none
  transfer : Option RealEstateLaw.TransferTerms := none
  credited : Option (Nat × California.Date × California.Date) := none
  deriving Repr, FromJson, ToJson

structure RealtyFlowDecision where
  settled : Option RealEstateLaw.SettledSale
  asset : Option AssetInterestValue
  collection : Option OffshoreAgentDue
  held : Option Withheld.HeldBoth
  exitHeld : Option Withheld.HeldBoth
  credit : Option RealEstateLaw.PartnerBalances
  deriving Repr, DecidableEq, ToJson

def priceRealty (x : RealtyFlowInputs) : RealtyFlowDecision :=
  { settled := x.direct.bind (resolve (RealEstateLaw.foreignGainRule "US:897"))
    asset := x.event.map assessInterestEvent
    collection := x.affidavit.map sellerAgentBill
    held := x.partner.bind fun q => (Withheld.partnership q).toOption
    exitHeld := x.transfer.bind fun q => do
      let .twoWithholdings u ← resolve (RealEstateLaw.interestsPaid "US:1446") (.exit q) | none
      return u
    credit := x.credited.bind fun h => resolve (RealEstateLaw.interestsPaid "US:1446") (.paid true h.1 h.2.1 h.2.2) }

def applyPriceRealty (x : RealtyFlowInputs) := some (priceRealty x)

def realtyExample : RealtyFlowInputs :=
  { direct := some (RealEstateLaw.onForeignSale true 800000),
    partner := some (Withheld.distributedShare true), credited := some (130000,⟨2025,9,15⟩,⟨2025,12,31⟩) }

def realtyStep (n : Nat) :=
  (priceRealty { direct := some (RealEstateLaw.onForeignSale true n) }).settled.map
    (fun q => (q.federalHeldCents,q.californiaHeldCents))

theorem price_threshold_and_credit : realtyStep 300000 = some (0,615000) ∧
    realtyStep 300001 = some (3000010,615000) ∧ realtyStep 1000001 = some (15000015,615000) := by decide +kernel

def assetFIRPTARows (x : RealtyFlowInputs) : TradeRows :=
  let v := priceRealty x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let deal (k : AssetFlow) := x.event.any (fun a => a.kind == k)
  let given := x.event.bind AssetInterestEvent.qualified
  let pension := x.event.bind AssetInterestEvent.pension
  let fund := x.event.bind AssetInterestEvent.fund
  let security := x.event.map AssetInterestEvent.interest
  let earn (b : Bool) := pay (b && v.asset.isSome) ((v.asset.map AssetInterestValue.gainCents).getD 0)
  let stock (f : International.Interest → Bool) := ok (security.any f)
  let first := security.bind (fun z => z.valuationsShorterHoldingOrFiveYears.head?)
  let qfund (f : FIRPTAControl → Bool) := ok (fund.any f)
  let qsh (f : RealShareholderTest → Bool) := ok (given.any f)
  let psn (f : RealPensionTest → Bool) := ok (pension.any f)

  List.flatten
    [[[earn true, cashProjection v.settled (fun z => z.assessed.gainBoth)],
      [earn (x.event.any (fun a => !a.company)), cashProjection v.settled (fun z => z.assessed.federalIncomeTax)],
      [earn (x.event.any AssetInterestEvent.company)],
      [earn true, cashProjection v.settled (fun z => z.assessed.gainBoth)],
      [centProjection v.asset (fun z => z.minimumTaxFloorCents)],
      [cashProjection x.event (fun z => z.amti)],
      [centProjection v.asset (fun z => (z.gainCents + 100*(x.event.map AssetInterestEvent.otherGains).getD 0)-(z.lossCents + 100*(x.event.map AssetInterestEvent.otherAllowedLosses).getD 0))],
      [centProjection v.asset (fun z => (z.gainCents + 100*(x.event.map AssetInterestEvent.otherGains).getD 0)-(z.lossCents + 100*(x.event.map AssetInterestEvent.otherAllowedLosses).getD 0))],
      [cashProjection x.event (fun z => z.otherGains)],
      [cashProjection x.event (fun z => z.otherAllowedLosses)],
      [centProjection v.asset (fun z => z.lossCents)],
      [ok (v.asset.any (fun z => z.transferredUSRPI))],
      [ok (v.asset.any (fun z => z.transferredUSRPI))],
      [stock International.Interest.directUSorVirginIslandsLand, ok x.direct.isSome],
      [stock International.Interest.domesticCorporationInterestNotJustDebt],
      [stock International.cleanHistory],
      [stock International.cleanHistory]],
     List.replicate 6 [stock International.Interest.noCurrentAndAllPriorCleansedAndNoPriorQIEOrPredecessor],
     [[stock (fun z => z.valuationsShorterHoldingOrFiveYears.any International.holdingCorp)],
      [cashProjection first (fun z => z.usRealInterests)],
      [cashProjection first (fun z => z.usRealInterests+z.otherRealty+z.businessRemainder)],
      [cashProjection first (fun z => z.usRealInterests)],
      [cashProjection first (fun z => z.otherRealty)],
      [cashProjection first (fun z => z.businessRemainder)],
      [stock (fun z => z.regularlyTradedClass && International.smallHolder z.isREIT z.maximumOwnedAfterAttribution)]],
     List.replicate 3 [checkIf x.event.isSome "Include foreign stock and proportionate property through partnerships trusts and estates"],
     List.replicate 6 [checkIf x.event.isSome "Substitute proportional assets recursively for corporate stock controlled 50% by value"],
     [[stock International.Interest.directUSorVirginIslandsLand],
      [stock International.Interest.directUSorVirginIslandsLand],
      [checkIf x.event.isSome "Confirm 318 attribution with 5% substituted"]],
     List.replicate 3 [earn (deal .distribution)],
     [[ok (x.event.any (fun z => z.transfereeSubject))],
      [ok (x.event.any (fun z => z.noBasisStepUp))],
      [ok (x.event.any (fun z => z.exceptionByRegulation))],
      [earn (deal .exchange)],
      [ok (x.event.any (fun z => z.exceptionByRegulation))],
      [ok (x.event.any (fun z => z.exceptionByRegulation))],
      [earn (deal .exchange)],
      [earn (deal .exchange)],
      [earn (deal .partnershipSale || deal .passThroughDistribution)],
      [earn (deal .exchange)],
      [ok (x.event.any (fun z => z.nonrecognitionWouldApply))],
      [traceIf false "Repealed"],
      [earn (deal .partnershipSale)],
      [ok (v.asset.any (fun z => z.qualifiedInvestment))],
      [earn (deal .qieDistribution)],
      [ok (v.asset.any (fun z => z.domesticControl))],
      [earn (deal .distribution && v.asset.any AssetInterestValue.domesticControl)],
      [ok (v.asset.any (fun z => z.qualifiedInvestment))],
      [stock International.Interest.isREIT],
      [qfund FIRPTAControl.ricCovered],
      [ok (v.asset.any (fun z => z.domesticControl))],
      [num (fund.map FIRPTAControl.peakForeignBP)]],
     List.replicate 4 [checkIf fund.isSome "Use shortest tenure, five years or period after June 18 1980"],
     [[num (fund.bind fundDomesticPercent)],
      [qfund (fun p => p.regularUS && p.testedHolderPeakBP < 500 && !p.actualKnowledgeForeign)],
      [qfund FIRPTAControl.higherTier],
      [qfund FIRPTAControl.listedHigher],
      [qfund FIRPTAControl.redeemableRIC],
      [num (fund.bind fundDomesticPercent)],
      [num (fund.bind fundDomesticPercent)],
      [earn (deal .wash)],
      [earn (deal .wash)],
      [qfund triggeringTrade897],
      [qfund (fun p => p.daysBeforeExDate > 0 && p.daysBeforeExDate ≤ 30)],
      [qfund (fun p => p.sameInterestOrRelated && p.acquireOffsetFromEx ≥ -30 && p.acquireOffsetFromEx ≤ 30)],
      [qfund (fun p => p.sameInterestOrRelated && p.acquireOffsetFromEx ≥ -30 && p.acquireOffsetFromEx ≤ 30)],
      [earn (deal .substitute || deal .replacementDividend)],
      [earn (deal .substitute)],
      [earn (deal .replacementDividend)],
      [earn (deal .substitute || deal .replacementDividend)],
      [qfund FIRPTAControl.gotDistribution],
      [qfund (fun p => p.regularUS && p.holderPeakYearBP ≤ 500)],
      [ok (v.asset.any (fun z => z.domesticElection))],
      [ok (x.event.any (fun z => z.company))],
      [ok (x.event.any (fun z => z.treatyNondiscrimination))],
      [ok (v.asset.any (fun z => z.domesticElection))],
      [ok (x.event.any (fun z => z.validRevocation))],
      [ok (v.asset.any (fun z => z.domesticElection))],
      [ok (x.event.any (fun z => z.ownersIncludingAbove5Waive))],
      [ok (x.event.any (fun z => z.conditionsSatisfiedElection))],
      [ok (x.event.any (fun z => z.ownersIncludingAbove5Waive))],
      [ok (v.asset.any (fun z => z.domesticElection))],
      [earn (deal .contribution)],
      [cashProjection x.event (fun z => z.amount)],
      [cashProjection x.event (fun z => z.basis+z.alreadyRecognized)],
      [cashProjection x.event (fun z => z.basis)],
      [cashProjection x.event (fun z => z.alreadyRecognized)],
      [stock (fun z => z.regularlyTradedClass && International.smallHolder z.isREIT z.maximumOwnedAfterAttribution)],
      [earn (deal .qieDistribution)]],
     List.replicate 3 [ok (v.asset.any (fun z => z.qualifiedShareholder))],
     List.replicate 3 [num (given.map RealShareholderTest.applicableInvestorsBP)],
     [[qsh RealShareholderTest.applies301Or302Or331],
      [earn (given.any RealShareholderTest.applies301Or302Or331)],
      [traceIf (given.any RealShareholderTest.applies301Or302Or331) "Remaining non-investor portion is dividend"]],
     List.replicate 3 [qsh RealShareholderTest.investorIsForeignPartnerWithMoreThan10],
     [[checkIf x.event.isSome "Confirm 318 attribution with 5% substituted"],
      [num (given.map RealShareholderTest.applicableInvestorsBP)],
      [ok (v.asset.any (fun z => z.qualifiedShareholder))],
      [ok (v.asset.any (fun z => z.qualifiedShareholder))],
      [qsh RealShareholderTest.treatyTraded],
      [qsh listedPartnershipK],
      [qsh satisfiesCIV],
      [qsh RealShareholderTest.records5],
      [qsh satisfiesCIV]],
     List.replicate 3 [qsh RealShareholderTest.treatyREITRate],
     List.replicate 4 [qsh RealShareholderTest.withholdingPTPHolding],
     [[qsh (fun p => p.designatedTransparent || p.designatedDeduction)],
      [qsh RealShareholderTest.designatedTransparent],
      [qsh RealShareholderTest.designatedDeduction],
      [centProjection v.asset (fun z => z.reallocatedGainCents)],
      [centProjection v.asset (fun z => z.reallocatedGainCents)],
      [centProjection v.asset (fun z => z.remainingOtherCents)],
      [cashProjection given (fun p => (p.dispositionGains+p.distributions : Nat)-p.dispositionLosses)],
      [cashProjection given (fun p => p.dispositionGains+p.distributions)],
      [cashProjection given (fun p => p.dispositionGains)],
      [cashProjection given (fun p => p.distributions)],
      [cashProjection given (fun p => p.dispositionLosses)],
      [num (given.map RealShareholderTest.highestShareBP)],
      [psn pensionIsQualified, psn RealPensionTest.wholeOwned],
      [psn pensionIsQualified],
      [psn RealPensionTest.abroad],
      [psn (fun p => p.stateFund || p.employerFund)],
      [psn RealPensionTest.stateFund],
      [psn RealPensionTest.employerFund],
      [psn (fun p => p.largestRightBP ≤ 500)],
      [psn RealPensionTest.reportsRegulated],
      [psn (fun p => p.contributionPreference || p.incomePreference)],
      [psn RealPensionTest.contributionPreference],
      [psn RealPensionTest.incomePreference],
      [psn RealPensionTest.qualifiedHolder]]]

def priceFIRPTARows (x : RealtyFlowInputs) : TradeRows :=
  let v := priceRealty x
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let deal (k : AssetFlow) := x.event.any (fun a => a.kind == k)
  let pension := x.event.bind AssetInterestEvent.pension
  let dhold (k : AssetFlow) := pay (deal k) ((v.asset.map AssetInterestValue.eventWithholdingCents).getD 0)
  let directHold := centProjection v.settled RealEstateLaw.SettledSale.federalHeldCents
  let cert (f : OffshoreAffidavit → Bool) := ok (x.affidavit.any f)
  let home := (x.direct.map (fun z => (Withheld.residence z.buyersUse, z.totalSalesPrice))).orElse fun _ => x.affidavit.map (fun z => (Withheld.residence z.price.home, z.price.realizedIncludingLiabilities))
  let psn (f : RealPensionTest → Bool) := ok (pension.any f)
  let ack := day (v.collection.bind OffshoreAgentDue.response)

  List.flatten
    [[[directHold, centProjection v.collection (fun z => z.buyerCents)],
      [ok (v.collection.any (fun z => z.exempt))],
      [ok (x.affidavit.any (fun z => RealEstateLaw.usableAffidavit z.statement))],
      [ok (x.affidavit.any (fun z => z.nonUSRPHCCert || z.cleansedCert))],
      [cert OffshoreAffidavit.nonUSRPHCCert],
      [cert OffshoreAffidavit.cleansedCert],
      [cert OffshoreAffidavit.certificateIssued],
      [cert OffshoreAffidavit.certificateIssued]],
     List.replicate 3 [cert OffshoreAffidavit.agreementOrExemption],
     [[cert OffshoreAffidavit.priorLiabilitySatisfied],
      [ok (home.any (fun p => p.1 && p.2 ≤ 300000))],
      [ok (home.any Prod.fst)],
      [ok (home.any (fun p => p.1 && p.2 ≤ 300000))],
      [cert OffshoreAffidavit.tradedClass],
      [ok (v.collection.any (fun z => !z.exempt))],
      [ok (v.collection.any (fun z => !z.exempt))],
      [ok (x.affidavit.any (fun z => z.statement.actualKnowledgeOfFalsity))],
      [ok (x.affidavit.any (fun z => z.statement.noticeFromAgent || z.actuallyNotified))],
      [ok (x.affidavit.any (fun z => z.statement.requiredCopyNotSubmitted))],
      [cert OffshoreAffidavit.washTransaction]],
     List.replicate 3 [cert OffshoreAffidavit.sentToSubstitute],
     [[cert OffshoreAffidavit.certifiesHolding],
      [checkIf x.affidavit.isSome "Check substitute attestation retention"],
      [centProjection (x.affidavit.bind fun z => z.price.maxCertifiedCents) id, directHold],
      [centProjection (x.affidavit.bind fun z => z.price.maxCertifiedCents) id, directHold],
      [centProjection v.collection (fun z => z.excessCents)],
      [centProjection (x.affidavit.bind fun z => z.price.maxCertifiedCents) id, directHold]],
     List.replicate 6 [ack],
     [[ok (home.any (fun p => Withheld.federalRate p.1 p.2 == 1000)), directHold],
      [ok (home.any Prod.fst)]],
     List.replicate 3 [ok (home.any (fun p => Withheld.federalRate p.1 p.2 == 1000)), directHold],
     List.replicate 4 [ok (v.collection.any (fun z => z.notice))],
     [[cert OffshoreAffidavit.agentAware],
      [cert OffshoreAffidavit.sellerAgentForeignCorp],
      [cert OffshoreAffidavit.agentAware],
      [ok (v.collection.any (fun z => z.notice))],
      [centProjection v.collection (fun z => z.agentCents)],
      [centProjection v.collection (fun z => z.agentCents)]],
     List.replicate 3 [cert OffshoreAffidavit.requiredToNotify],
     List.replicate 3 [cert OffshoreAffidavit.buyerAgent],
     List.replicate 3 [checkIf x.affidavit.isSome "Disbursement or recording alone excludes agent status"],
     [[dhold .domesticPassThrough],
      [ok (x.event.any (fun z => z.kind == .domesticPassThrough && !z.trustOwned))],
      [ok (x.event.any (fun z => z.trustOwned))],
      [dhold .distribution],
      [dhold .domesticRedemption],
      [dhold .passThroughDistribution],
      [dhold .partnershipSale],
      [dhold .qieDistribution],
      [checkIf x.event.isSome "Check coordination with 1446 and regulations"]],
     List.replicate 3 [ok x.affidavit.isSome],
     [[ok (v.asset.any (fun z => z.foreignPerson))],
      [ok (v.asset.any (fun z => z.foreignPerson))],
      [psn pensionIsQualified],
      [centProjection x.affidavit (fun z => z.maximumTaxCents+z.unpaidHoldingCents)],
      [centProjection x.affidavit (fun z => z.maximumTaxCents)],
      [centProjection x.affidavit (fun z => z.unpaidHoldingCents)],
      [centProjection x.affidavit (fun z => z.unpaidHoldingCents)],
      [ok (x.affidavit.any (fun z => z.qualifiedClosingPerson || z.buyerAgent))],
      [cert OffshoreAffidavit.qualifiedClosingPerson],
      [cert OffshoreAffidavit.buyerAgent]]]

def pricePartnershipAgentRows (x : RealtyFlowInputs) : TradeRows :=
  let v := priceRealty x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let paid := x.credited.filter (fun _ => v.credit.isSome)
  let alloc := x.partner.bind (fun z => match z.taxable with | .ecti e => some e | _ => none)

  List.flatten
    [[[centProjection v.held (fun z => z.usRequiredCents)],
      [cashProjection alloc (fun q => Withheld.cashECI q)],
      [ok (x.partner.any (fun z => z.nonpublicForeignPartnerNoUnresolvedExemptionOrDebtLimits))]],
     List.replicate 3 [centProjection v.held (fun z => z.usRequiredCents)],
     [[ok (x.partner.any (fun z => z.kind == .individual))],
      [ok (x.partner.any (fun z => z.kind != .individual))],
      [cashProjection alloc (fun q => Withheld.cashECI q)]],
     List.replicate 3 [checkIf alloc.isSome "Include separately stated ECTI and depletion, exclude nonforeign shares"],
     [[centProjection paid (fun t => t.1)],
      [day (paid.map fun t => if t.2.1.stamp < t.2.2.stamp then t.2.1 else t.2.2)],
      [day (paid.map fun t => t.2.1)],
      [day (paid.map fun t => t.2.2)],
      [ok (x.partner.any (fun z => z.nonpublicForeignPartnerNoUnresolvedExemptionOrDebtLimits))],
      [centProjection v.exitHeld (fun z => z.usRequiredCents)],
      [ok (x.transfer.any (fun z => RealEstateLaw.usableAffidavit z.certificate))],
      [ok (x.transfer.any (fun z => !RealEstateLaw.usableAffidavit z.certificate))],
      [ok (x.transfer.any (fun z => z.certificate.actualKnowledgeOfFalsity || z.certificate.noticeFromAgent))],
      [ok (x.transfer.any (fun z => z.certificate.requiredCopyNotSubmitted))],
      [centProjection v.collection (fun z => z.agentCents)],
      [centProjection (x.transfer.bind RealEstateLaw.TransferTerms.reducedWithholdingCents) id],
      [centProjection v.exitHeld (fun z => z.withheldOnNextDistributionCents), centProjection v.exitHeld (fun z => z.balanceAfterDistributionCents)],
      [cashProjection x.transfer (fun z => z.amountRealized)]],
     List.replicate 3 [checkIf x.partner.isSome "Check publicly traded partnership and regulatory reductions"],
     List.replicate 3 [checkIf x.partner.isSome "Section 6655 corporate installment timing with regulatory adjustments"]]

def foreignRealtyCalcRule (k : String) (x : RealtyFlowInputs) : Option (Resolution RealtyFlowDecision) := do
  guard (["US:897","US:1445","US:1446"].contains k)
  let r ← applyPriceRealty x
  return .onlyWhen true r r

theorem foreignRealtyCalc_exact (k : String) (x : RealtyFlowInputs) (r : RealtyFlowDecision) :
    resolve (foreignRealtyCalcRule k) x = some r ↔ permits (foreignRealtyCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ForeignRealtyQuestion where
  | assetFIRPTA (facts : RealtyFlowInputs)
  | priceFIRPTA (facts : RealtyFlowInputs)
  | pricePartnershipAgent (facts : RealtyFlowInputs)
  deriving Repr, ToJson, FromJson

def foreignRealtyPlan : ForeignRealtyQuestion → Plan TradeEffect
  | .assetFIRPTA x => ⟨"US:897",assetFIRPTARows x⟩
  | .priceFIRPTA x => ⟨"US:1445",priceFIRPTARows x⟩
  | .pricePartnershipAgent x => ⟨"US:1446",pricePartnershipAgentRows x⟩

abbrev foreignRealtyRule := readPlan foreignRealtyPlan
theorem foreignRealty_cases (k : String) (x : ForeignRealtyQuestion) (v : Judgments TradeEffect) :
    resolve (foreignRealtyRule k) x = some v ↔ permits (foreignRealtyRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
