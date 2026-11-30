import TaxLaw.DebtInstrumentEligibility

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Interest

structure DiscountPeriod where
  interest : Interest.Discount
  security : Interest.Yield
  corporateIssuer : Bool
  sCorporation : Bool
  issued : California.Date
  sameIssuerExchangeExemptPredecessor : Bool
  contingent871 : Bool
  related108 : Bool
  secretaryExtended : Bool
  adjustedBenchmarkPermitted : Bool
  lastPermittedPaymentDatesIncludeOtherDebtAndStock : Bool
  corporateHolder : Bool
  receivedDisqualified : Nat
  hypotheticalDividend : Nat
  deriving Repr, ToJson, FromJson

def suspendAHYDO (x : DiscountPeriod) :=
  x.issued.valid && suspendedExchange x.issued.stamp x.sameIssuerExchangeExemptPredecessor
    x.contingent871 x.related108 x.secretaryExtended

def corporateAHYDO (x : DiscountPeriod) :=
  x.corporateIssuer && highYield x.security && !x.sCorporation && !suspendAHYDO x

def dailyOID (x : DiscountPeriod) :=
  let d := {x.interest with highYieldNonSNotSuspended:=corporateAHYDO x}
  if x.issued.valid && discountApplies d &&
    (!x.corporateIssuer || x.lastPermittedPaymentDatesIncludeOtherDebtAndStock) &&
    (!corporateAHYDO x || d.disqualifiedNow*x.security.toMaturity≤prohibitedNumerator x.security)
  then some (accrual d) else none

def issuerOID (x : DiscountPeriod) : List EstimateLine :=
  let s := dailyOID x
  let p := x.interest
  let a := x.security
  let ok := s.isSome
  let y := ok && corporateAHYDO x
  let (related,cfc) := match p.holder with
    | .ordinary => (false,false)
    | .relatedForeign .. => (true,false)
    | .relatedCfcOrPfic _ => (true,true)
  let deduction := knownDollars (s.map (·.timingAllowed))
  let rel := metTest related
  let div := baseLine y (dividendEquivalent x.corporateHolder x.receivedDisqualified x.hypotheticalDividend)
  let suspended := metTest (suspendAHYDO x)
  [deduction ++ missingEstimate (!ok) "Check instrument, payment assumptions and current allocation.",
   metTest ok,metTest p.instrument1275OutsideNaturalLoanException,baseLine ok p.currentDailyPortions.sum,
   baseLine (ok && p.shortCash1283) p.paidAgainstEligible,rel,metTest cfc,taxLine related "Regulatory exceptions.",
   rel,rel,rel,taxLine (!p.instrument1275OutsideNaturalLoanException) "Check natural-person loan exception.",
   deduction,knownDollars (s.map (·.permanentlyDenied)),knownDollars (s.map (·.deferred)),
   metTest x.lastPermittedPaymentDatesIncludeOtherDebtAndStock,div,div,
   baseLine y x.receivedDisqualified,baseLine y x.hypotheticalDividend,
   fractionLine y (prohibitedNumerator a) a.toMaturity,baseLine y a.discount,
   fractionLine y (a.totalReturn*disqualifiedYield a) a.toMaturity,rateAtRow y (disqualifiedYield a) 10000,
   taxLine x.sCorporation "Exception for S period.",taxLine y "Special E&P treatment under (e)(5)(E).",
   suspended,suspended,metTest x.secretaryExtended,metTest (highYield a),
   taxLine ok "See §§1288 and 1275(b)."]

def testedYieldRows (x : DiscountPeriod) : List EstimateLine :=
  let a := x.security
  let high := metTest (highYield a)
  let accrual := a.afterFive.find? fun p => 10000*p.incomeToClose > 10000*p.interestToClose+a.issuePrice*a.toMaturity
  let p := accrual.getD ⟨0,0⟩
  let discount := metTest accrual.isSome
  let rate := rateAtRow true
  let terms := metTest x.lastPermittedPaymentDatesIncludeOtherDebtAndStock
  let regulations := taxLine true "Apply Treasury debt and avoidance rules."
  [high,metTest a.termOverFive,metTest (a.toMaturity≥a.benchmark+500),rate a.benchmark 10000,rate 5 100,
   discount,metTest x.adjustedBenchmarkPermitted,discount,baseLine accrual.isSome p.incomeToClose,
   fractionLine accrual.isSome (10000*p.interestToClose+a.issuePrice*a.toMaturity) 10000,
   baseLine accrual.isSome p.interestToClose,fractionLine true (a.issuePrice*a.toMaturity) 10000,
   terms,terms,terms,terms,taxLine true "Instrument under §1275(a).",regulations,regulations,regulations]

def testedOID : DiscountPeriod :=
  ⟨⟨true,[450,230],100,150,500,.ordinary,false,true⟩,
   ⟨true,[⟨1800,300⟩],10000,450,1200,7300,2600⟩,true,false,⟨2025,1,2⟩,false,false,false,false,false,true,true,150,100⟩

theorem unpaid_high_yield :
    dailyOID testedOID=some ⟨150,500,130⟩ ∧
    dailyOID {testedOID with sCorporation:=true,interest:={testedOID.interest with disqualifiedNow:=0}}=some ⟨0,780,0⟩ := by decide

end TaxLaw.IncomeDeductionsLaw
