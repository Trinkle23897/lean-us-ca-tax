import TaxLaw.MarketEntries
import TaxLaw.CorporateExcise

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive Holder4982 where
  | qualifiedTrust | variableContract | protectedExempt | exemptRIC | seed | taxable
  deriving BEq, Repr, ToJson, FromJson

structure FundPayoutYear where
  -- Calendar-year ordinary base before deficiency adjustments and deferrals.
  -- Capital amounts and mark-to-market must already use the selected period.
  ordinary : Int
  capitalGainNetIncome : Nat
  netCapitalGain : Nat
  dividends561 : Nat
  priorGrossedRequired : Nat := 0
  priorDistributed : Nat := 0
  taxableUnder857or852 : Nat := 0
  excludedDividendPart : Nat := 0
  deficiencyDividendPaid : Nat := 0
  deficiencyOrdinaryAdjustment : Int := 0
  deficiencyCapitalAdjustment : Int := 0
  correctedNetOrdinaryLoss : Option Nat := none
  -- RIC-only fields.
  yearEndMonth : Nat := 12
  electedActualTaxYear : Bool := false
  specifiedGainsAfterEnd : Nat := 0
  specifiedLossAfterEnd : Nat := 0
  deferredLossElection : Nat := 0
  priorDeferredNet : Int := 0
  estimatedBaseElected : Nat := 0
  priorEstimatedBase : Nat := 0
  shareholderKindsThroughout : List Holder4982 := [.taxable]
  seedInvestment : Nat := 0
  deriving Repr, ToJson, FromJson

def exemptHolders4982 (x : FundPayoutYear) :=
  !x.shareholderKindsThroughout.isEmpty && x.shareholderKindsThroughout.all (fun k =>
    k != .taxable && (k != .seed || x.seedInvestment ≤ 250000))
def yearEndChoice (x : FundPayoutYear) :=
  x.electedActualTaxYear && (x.yearEndMonth == 11 || x.yearEndMonth == 12)
def gainEndMonth (reit : Bool) (x : FundPayoutYear) :=
  if reit then 12 else if yearEndChoice x then x.yearEndMonth else 10
def deferredPayoutIncome (reit : Bool) (x : FundPayoutYear) : Int :=
  if reit then 0 else
    (if gainEndMonth false x == 12 then 0 else (x.specifiedGainsAfterEnd : Int)-x.specifiedLossAfterEnd) -
    (if x.yearEndMonth == 12 then 0 else x.deferredLossElection : Nat)
def payoutOrdinary (reit : Bool) (x : FundPayoutYear) : Int :=
  x.ordinary+x.deficiencyOrdinaryAdjustment+(if reit then 0 else x.priorDeferredNet)-
    deferredPayoutIncome reit x
def payoutLoss (reit : Bool) (x : FundPayoutYear) :=
  x.correctedNetOrdinaryLoss.getD (-(payoutOrdinary reit x)).toNat
def fundDividends (x : FundPayoutYear) := x.dividends561+x.deficiencyDividendPaid-x.excludedDividendPart

def reserve498x (reit : Bool) (x : FundPayoutYear) : SpecialExcise.Reserve :=
  let gains := ((x.capitalGainNetIncome : Int)+x.deficiencyCapitalAdjustment).toNat
  let cap := max (if reit then 0 else x.netCapitalGain) (gains-payoutLoss reit x)
  let estimated := if reit then 0 else x.estimatedBaseElected
  let reversed := if reit then 0 else x.priorEstimatedBase
  ⟨reit || !exemptHolders4982 x,(payoutOrdinary reit x).toNat,cap,
   fundDividends x + x.taxableUnder857or852+estimated-reversed,
   x.priorDistributed,x.priorGrossedRequired⟩

structure DistributionExcise where
  taxable : Bool
  capitalEndMonth : Nat
  deferredToJanuary : Int
  priorShort : Nat
  priorPaidOver : Nat
  grossedRequired : Nat
  distributed : Nat
  shortageThousandths : Nat
  taxCents : Nat
  estimatedReversalNext : Nat
  deriving Repr, DecidableEq, ToJson

def investmentCharge (reit : Bool) (x : FundPayoutYear) : DistributionExcise :=
  let a := reserve498x reit x
  let missing := x.priorGrossedRequired-x.priorDistributed
  let prior := x.priorDistributed-x.priorGrossedRequired
  let basis := if a.qualifyingAndNotExcepted then SpecialExcise.shortage reit a else 0
  ⟨a.qualifyingAndNotExcepted,gainEndMonth reit x,deferredPayoutIncome reit x,missing,prior,
    missing+a.ordinaryNonnegative+a.netCapitalNonnegativeThroughApplicableEnd,
    a.distributedBase+prior,basis,(4*basis+500)/1000,if reit then 0 else x.estimatedBaseElected⟩

def distributionBaseRows (reit : Bool) (x : FundPayoutYear) : TradeRows :=
  let a := reserve498x reit x
  let b := investmentCharge reit x
  let ordinary := (if reit then 850 else 980)*a.ordinaryNonnegative
  let cap := (if reit then 950 else 982)*a.netCapitalNonnegativeThroughApplicableEnd
  let amt (v : Nat) := valueIf b.taxable v
  let mills (v : Nat) := ratioIf b.taxable v 1000

  [[ratioIf b.taxable b.taxCents 100],
   [mills (ordinary+cap+1000*b.priorShort)],
   [amt b.distributed],
   [mills (ordinary+cap+1000*b.priorShort)],
   [mills (ordinary+cap+1000*b.priorShort)],
   [mills ordinary],
   [mills cap],
   [amt b.priorShort],
   [amt a.priorGrossedRequired],
   [amt a.priorDistributed]] ++
  List.replicate 3 [amt b.grossedRequired] ++
  [[amt b.distributed],
   [amt b.distributed],
   [amt (fundDividends x)],
   [amt x.taxableUnder857or852],
   [amt b.priorPaidOver],
   [amt a.priorDistributed],
   [amt a.priorGrossedRequired]]


def reitObligationRows (x : FundPayoutYear) : TradeRows :=
  let a := reserve498x true x
  distributionBaseRows true x ++

  [[valueIf true (fundDividends x)],
   [dateIf true ⟨2026,3,15⟩]] ++
  List.replicate 5 [valueIf true a.ordinaryNonnegative] ++
  [[valueIf true x.capitalGainNetIncome],
   [valueIf true a.netCapitalNonnegativeThroughApplicableEnd],
   [valueIf true (payoutLoss true x)],
   [valueIf true x.deficiencyDividendPaid],
   [valueIf true x.deficiencyDividendPaid],
   [valueIf true x.deficiencyOrdinaryAdjustment, valueIf true x.deficiencyCapitalAdjustment]]


def ricObligationRows (x : FundPayoutYear) : TradeRows :=
  let a := reserve498x false x
  let q := a.qualifyingAndNotExcepted
  let amt (v : Nat) := valueIf q v
  let endMonth := gainEndMonth false x
  let qualify (k : Holder4982) := traceIf (x.shareholderKindsThroughout.contains k) "Qualifying holder"
  distributionBaseRows false x ++

  [[amt (fundDividends x)],
   [amt (fundDividends x)],
   [amt x.excludedDividendPart],
   [amt x.estimatedBaseElected],
   [amt x.estimatedBaseElected],
   [amt x.priorEstimatedBase],
   [amt x.estimatedBaseElected],
   [dateIf q ⟨2026,3,15⟩]] ++
  List.replicate 5 [amt a.ordinaryNonnegative] ++
  [[countIf q endMonth, amt x.capitalGainNetIncome],
   [amt a.netCapitalNonnegativeThroughApplicableEnd],
   [amt x.netCapitalGain],
   [amt x.netCapitalGain],
   [amt (payoutLoss false x)],
   [amt x.deficiencyDividendPaid],
   [amt x.deficiencyDividendPaid],
   [valueIf q x.deficiencyOrdinaryAdjustment, valueIf q x.deficiencyCapitalAdjustment]] ++
  List.replicate 4 [countIf (q && yearEndChoice x) endMonth] ++
  [[traceIf (q && yearEndChoice x) "Consent to revoke required"],
   [valueIf (q && endMonth != 12) ((x.specifiedGainsAfterEnd : Int)-x.specifiedLossAfterEnd)],
   [valueIf (q && endMonth != 12) ((x.specifiedGainsAfterEnd : Int)-x.specifiedLossAfterEnd)],
   [valueIf (q && endMonth != 12) x.specifiedGainsAfterEnd],
   [valueIf (q && endMonth != 12) x.specifiedLossAfterEnd],
   [countIf (q && yearEndChoice x) endMonth],
   [countIf q endMonth],
   [countIf q endMonth]] ++
  List.replicate 3 [valueIf (q && x.yearEndMonth != 12) x.deferredLossElection] ++
  [[valueIf (!q) 0],
   [qualify .qualifiedTrust],
   [qualify .variableContract],
   [qualify .protectedExempt],
   [qualify .exemptRIC],
   [valueIf (x.shareholderKindsThroughout.contains .seed && x.seedInvestment ≤ 250000) x.seedInvestment]]


structure TwoFundTypes where
  isREIT : Bool
  payout : FundPayoutYear
  deriving Repr, ToJson, FromJson

def chargeFund (x : TwoFundTypes) : Option DistributionExcise := do
  let p := x.payout
  guard (p.yearEndMonth ≥ 1 && p.yearEndMonth ≤ 12 &&
    p.excludedDividendPart ≤ p.dividends561+p.deficiencyDividendPaid)
  guard (x.isREIT || (p.netCapitalGain ≤ ((p.capitalGainNetIncome : Int)+p.deficiencyCapitalAdjustment).toNat &&
    p.priorEstimatedBase ≤ fundDividends p+p.taxableUnder857or852+p.estimatedBaseElected))
  return investmentCharge x.isREIT p

def distributionFund : FundPayoutYear :=
  {ordinary := -2000, capitalGainNetIncome := 5000, netCapitalGain := 4000, dividends561 := 2000}
theorem ric_retains_capital_floor :
    (investmentCharge true distributionFund).taxCents = 3400 ∧
    (investmentCharge false distributionFund).taxCents = 7712 := by decide +kernel
theorem organizational_seed_exemption :
    exemptHolders4982 {distributionFund with shareholderKindsThroughout := [.qualifiedTrust,.seed], seedInvestment := 250000} = true ∧
    exemptHolders4982 {distributionFund with shareholderKindsThroughout := [.qualifiedTrust,.seed], seedInvestment := 250001} = false := by decide +kernel

def fundDistributionsCalcRule (k : String) (x : TwoFundTypes) : Option (Resolution DistributionExcise) := do
  guard (["US:4981","US:4982"].contains k)
  let r ← chargeFund x
  return .onlyWhen true r r

theorem fundDistributionsCalc_exact (k : String) (x : TwoFundTypes) (r : DistributionExcise) :
    resolve (fundDistributionsCalcRule k) x = some r ↔ permits (fundDistributionsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive FundDistributionIssue where
  | reitObligation (facts : FundPayoutYear)
  | ricObligation (facts : FundPayoutYear)
  deriving Repr, ToJson, FromJson

def fundDistributionsPlan : FundDistributionIssue → Plan TradeEffect
  | .reitObligation x => ⟨"US:4981",reitObligationRows x⟩
  | .ricObligation x => ⟨"US:4982",ricObligationRows x⟩

abbrev fundDistributionsRule := readPlan fundDistributionsPlan
theorem fundDistributions_cases (k : String) (x : FundDistributionIssue) (v : Judgments TradeEffect) :
    resolve (fundDistributionsRule k) x = some v ↔ permits (fundDistributionsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
