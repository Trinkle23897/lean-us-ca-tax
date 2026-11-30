import TaxLaw.RemediationAndWoodlots
import TaxLaw.HolderElectionsAndCoupons

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure Call171 where
  atCallCents : Nat
  yieldToCallTimesTenMillion : Nat
  preCallPremiumIfMaturity : Nat
  preCallPremiumIfCalled : Nat
  useForExemptBondUnderRegulation : Bool
  redeemedThisYearCents : Option Nat := none
  lossBasisAtYearStart : Nat := 0
  deriving Repr, ToJson, FromJson

structure Bond171 where
  terms : CompanyGroupLaw.HeldPremium
  oneEarlierCall : Option Call171 := none
  substitutedBasisExchangeFMV : Option Nat := none
  exchangeOfBonds368 : Bool := false
  excludedFromPriorBond : Nat := 0
  amortizationAdjustmentAtElection : Nat := 0
  exemptDealer : Bool := false
  deriving Repr, ToJson, FromJson

def basis171 (p : Bond171) :=
  let start := p.terms.adjustedCentsBeforePeriod
  (if p.exchangeOfBonds368 then start-p.excludedFromPriorBond
   else min start (p.substitutedBasisExchangeFMV.getD start)) -
     p.terms.conversionValueInThatBasis - p.amortizationAdjustmentAtElection

def callTest171 (p : Bond171) (c : Call171) :=
  if p.terms.taxableInThisJurisdiction then decide (c.preCallPremiumIfCalled<c.preCallPremiumIfMaturity)
  else c.useForExemptBondUnderRegulation

def repayment171 (p : Bond171) : DebtCost.Coupon :=
  let b := {CompanyGroupLaw.underlyingBond p.terms with adjustedAcquisitionAtOpenCents:=basis171 p}
  match p.oneEarlierCall with
  | some c => if callTest171 p c then
      {b with principalAtMaturityCents:=c.atCallCents,yieldPerPeriodTimesTenMillion:=c.yieldToCallTimesTenMillion}
    else b
  | none => b

def lines171 (p : Bond171) : List EstimateLine :=
  let b := repayment171 p
  let ok := DebtCost.couponOK b && (p.oneEarlierCall.isSome || p.terms.regularNoncallableFixedWithNoRegulatoryOverride)
  let applied := ok && (!b.taxable || b.electionCoversThisTaxableBond)
  let taxable := applied && b.taxable
  let exempt := applied && !b.taxable
  let v := DebtCost.settle b
  let c := p.oneEarlierCall.getD ⟨0,0,0,0,false,none,0⟩
  let early := p.oneEarlierCall.any (callTest171 p)
  let called := taxable && c.redeemedThisYearCents.isSome
  let ex := p.substitutedBasisExchangeFMV.isSome && !p.exchangeOfBonds368
  let t := metTest
  let money := installmentLine applied
  [t applied,installmentLine taxable v.amortizedCents,installmentLine exempt 0,
   money (p.terms.adjustedCentsBeforePeriod-v.amortizedCents),money (DebtCost.remainingPremium b),
   money (basis171 p),installmentLine taxable b.principalAtMaturityCents,
   installmentLine exempt b.principalAtMaturityCents,money p.amortizationAdjustmentAtElection,
   money p.terms.conversionValueInThatBasis,money v.amortizedCents ++
     installmentLine called (c.lossBasisAtYearStart-max (c.redeemedThisYearCents.getD 0) p.terms.principal),
   rateAtRow applied b.yieldPerPeriodTimesTenMillion 10000000,money (basis171 p),
   money (DebtCost.interestYield b),installmentLine (taxable && early) c.atCallCents,
   t ex,t (ex || p.exchangeOfBonds368),t p.substitutedBasisExchangeFMV.isSome,
   installmentLine ex (basis171 p),installmentLine p.exchangeOfBonds368 p.excludedFromPriorBond,
   t taxable,t b.electionCoversThisTaxableBond,t b.obligationOtherThanInventoryOrCustomerSales,
   t taxable,installmentLine taxable v.amortizedCents,installmentLine taxable v.incomeCents,
   t b.taxable,taxLine p.exemptDealer "Dealer rules in §75."]

def taxablePremium : Bond171 := {terms:=CompanyGroupLaw.premiumExample true false}

theorem cap_carries_through_substitution (p : Bond171) (fmv : Nat)
    (h : p.substitutedBasisExchangeFMV=some fmv) (k : p.exchangeOfBonds368=false) :
    basis171 p≤fmv := by
  simp only [basis171,h,k,Bool.false_eq_true,↓reduceIte,Option.getD_some]
  omega

end TaxLaw.IncomeDeductionsLaw
