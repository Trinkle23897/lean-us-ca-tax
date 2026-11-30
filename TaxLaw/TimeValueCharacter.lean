import TaxLaw.QualifiedMarketMarks
import TaxLaw.ProportionalTrustYears

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

/-- The indefinite case lists daily-compounded short-term periods
    ending on the earlier of disposition and cessation of conversion.
    Rates in both branches are the adjusted 120% rates. -/
structure ConversionInvestment where
  transaction : Markets.TimeContract
  dailyIndefinite : Option (List Reciprocal.Span) := none
  commoditiesTrader : Bool := false
  builtInLossLong : Option Bool := none
  recognizedCapitalRatesBasisAndNettingVerified : Bool
  deriving Repr, ToJson, FromJson

def imputedConversionCost (x : ConversionInvestment) : Option Nat := do
  let c := x.transaction
  guard x.recognizedCapitalRatesBasisAndNettingVerified
  match x.dailyIndefinite with
  | none =>
    guard (c.completedHalfYears ≤ 100 && c.semiannual120PercentAFRNominalBP ≤ 10000)
    return Markets.imputed c
  | some spans =>
    guard (!spans.isEmpty && spans.all (fun s => s.days ≤ 366 && s.annualBP ≤ 10000))
    return Reciprocal.interestCents c.netInvestment spans-c.reductionsAndPriorOrdinary

def conversionPosting (x : ConversionInvestment) : Option Markets.Entry := do
  let c := x.transaction
  let cap ← imputedConversionCost x
  if !Markets.applies1258 c then return Markets.converted c
  let loss := c.investmentBasisBeforeTransaction-c.whenIncludedValue
  let closing : Int := (c.terminationProceeds:Int)-c.investmentBasisBeforeTransaction+loss
  let ordinary := min closing.toNat cap
  let e := Markets.categorized c.otherwiseLong (closing-ordinary)
  let prior := Markets.categorized (x.builtInLossLong.getD c.otherwiseLong) (-(loss:Int))
  return {e.plus prior with ordinary}

def conversionInvestmentRows (x : ConversionInvestment) : TradeRows :=
  let c := x.transaction
  let r := conversionPosting x
  let e := r.getD {}
  let applies := r.isSome && Markets.applies1258 c
  let interest := (imputedConversionCost x).getD 0
  let loss := c.investmentBasisBeforeTransaction-c.whenIncludedValue
  let kind := c.position
  let dealer := c.ordinaryDealerOrCommoditiesTrader
  let investor := dealer && c.limitedInterestExceptionToExclusion
  let built : Bool := applies && loss>0
  [[impactIf r.isSome e,checkIf r.isNone "Verify capital disposition, rates, netting and reductions"],
   [valueIf applies (e.net+loss)],[traceIf applies "Recognized termination of conversion position"],
   [valueIf applies e.ordinary],[valueIf applies interest],
   [ratioIf applies 120 100,traceIf applies "Stop accrual at cessation if earlier"],
   [valueIf applies c.reductionsAndPriorOrdinary],[traceIf applies "Net prior ordinary income and regulatory reductions"],
   [traceIf applies "Conversion transaction"],[traceIf c.expectedReturnSubstantiallyAllTimeValue "Time value return"],
   [traceIf (kind != .other) "Qualifying form"],
   [traceIf (kind == .simultaneousSaleContract) "Contemporaneous acquisition and contract to sell"],
   [traceIf (kind == .straddle) "Applicable straddle"],
   [traceIf (kind == .marketedAsCapital) "Marketed capital treatment"],
   [traceIf (kind == .regulatoryEquivalent) "Specified transaction"],
   [traceIf applies "Apply rate and basis rules"],[traceIf (kind == .straddle) "Use §1092(c) straddle definition"],
   [valueIf applies interest],[ratioIf (applies && x.dailyIndefinite.isNone) c.semiannual120PercentAFRNominalBP 10000],
   [countIf (applies && x.dailyIndefinite.isSome) (((x.dailyIndefinite.getD []).map (·.days)).sum)],
   [valueIf built loss],[valueIf built c.whenIncludedValue],
   [impactIf built (Markets.categorized (x.builtInLossLong.getD c.otherwiseLong) (-(loss:Int)))],
   [valueIf built loss],[valueIf applies c.netInvestment,traceIf applies "Include entry fair values"],
   [traceIf (dealer && !investor) "Dealer exception"],
   [traceIf (dealer && !x.commoditiesTrader) "Ordinary options dealing"],
   [traceIf (dealer && x.commoditiesTrader) "Ordinary commodities contract trading"],
   [traceIf dealer "Require qualifying status"],[traceIf (dealer && !x.commoditiesTrader) "Dealer under §1256(g)(8)"],
   [traceIf (dealer && x.commoditiesTrader) "Contract market member or qualifying exchange rights"],
   [traceIf investor "Limited investor overrides dealer exclusion"],
   [traceIf (investor && c.expectedReturnSubstantiallyAllTimeValue) "Investor receives time value"],
   [traceIf (investor && kind == .marketedAsCapital) "Investment sold as capital return"],
   [traceIf (investor && kind == .regulatoryEquivalent) "Prescribed interest"]]

def accruedForward (loss : Nat) : ConversionInvestment :=
  {transaction := (Markets.pairedSale loss).term,recognizedCapitalRatesBasisAndNettingVerified := true}

theorem separate_built_in_loss_preserved :
    conversionPosting (accruedForward 30000) = some (Markets.converted (Markets.pairedSale 30000).term) ∧
    (conversionPosting {accruedForward 30000 with builtInLossLong := some false}).map
      (fun r => (r.ordinary,r.capital,r.net)) = some (9273,⟨-30000,10727⟩,-10000) := by decide +kernel
end TaxLaw.BusinessCreditsLaw
