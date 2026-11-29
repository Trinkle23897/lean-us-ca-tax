import TaxLaw.CompanyDistributions
import TaxLaw.LossResident

namespace TaxLaw.Payout
open Lean

structure StakeBook where
  stockCost : Nat
  issuerBasisTax : Nat
  issuerBasisEP : Nat
  openingEP : Int
  adjustmentFromOperationsBeforeGainAndTaxes : Int
  deriving Repr, FromJson, ToJson

structure Outflow where
  company : Corp.Corporation2025
  money : Nat
  assetValue : Nat
  mortgageTakenSubjectTo : Nat
  us : StakeBook
  state : StakeBook
  wages : Nat
  holding : Taxable.Holding
  /-- One December 31, 2025 cash and/or property distribution
      to the sole individual common shareholder of a domestic C
      corporation. No DRD, sale, redemption, other distributions,
      disguised consideration, PHC, pre-1913 amounts, preferential
      gain classes, risk reductions, substituted holding, timing
      or minimum-tax basis differences. Both E&P measures take
      the two actual corporate liabilities for this year. -/
  exclusiveYearEndDistributionAndEPReviewed : Bool
  deriving Repr, FromJson, ToJson

def parcel (x : Outflow) (basis : Nat) : Assets :=
  ⟨x.money,x.assetValue,basis,0,0,x.mortgageTakenSubjectTo,0⟩

structure Roll where
  corporateGain : Nat
  earnings : Earnings
  investor : Shareholder
  deriving Repr, ToJson, DecidableEq

def incidence (x : Outflow) (b : StakeBook) (tax : Int) :=
  let a := parcel x b.issuerBasisTax
  let before := x.company.operatingProfit+b.adjustmentFromOperationsBeforeGainAndTaxes-tax
  let e := adjust (parcel x b.issuerBasisEP) b.openingEP before
  Roll.mk (corporateGain a) e (distribution a b.stockCost e.available 0)

structure Pair where
  federal : Roll
  state : Roll
  preferential : Nat
  company : Corp.Both
  owner : Personal.Output
  deriving Repr, ToJson

def gainCompany (c : Corp.Corporation2025) (u ca : Int) :=
  {c with federalAdjustment := c.federalAdjustment+u,
          stateAdjustmentBeforeSourcing := c.stateAdjustmentBeforeSourcing+ca}

def commonC (f : Corp.Corporation2025) :=
  (match f.state.apportionment with | .allHere => true | _ => false) &&
    f.nonbusinessElsewhere == 0 && f.us.retained.isNone && f.state.solicitation.isNone &&
    !Corp.applicable f.us.group && f.us.erosion.benefits == 0

def ordinaryOwner (wages : Nat) (longTerm : Bool) (gain : Int) (adjustment : Int) : Personal.Input :=
  let o := Loss.simpleReturn {Loss.zero with wagesOneEarner := wages} 0 0 0 0
  let h := {o.base.household with longTermGains := if longTerm then gain else 0,
                                  shortTermGains := if longTerm then 0 else gain}
  let s := {o.base.california with adjustments := Loss.adjustment 0 adjustment}
  {o with base := {o.base with household := h,california := s}}

def distribute (x : Outflow) : Except String Pair := do
  if !x.exclusiveYearEndDistributionAndEPReviewed || !commonC x.company || x.wages < 60000 ||
      x.mortgageTakenSubjectTo > x.assetValue || x.holding.exDividend.stamp != 20251231 ||
      x.holding.preferredPeriodDays.isSome || !x.holding.riskReduced.isEmpty ||
      !(ISO.afterMonths x.holding.bought 12).valid then
    throw "Review distribution dates, E&P, taxpayer, liabilities and corporate treatment"
  let g := fun b : StakeBook => corporateGain (parcel x b.issuerBasisTax)
  let issuer ← Corp.calculate (gainCompany x.company (g x.us) (g x.state))
  let u := incidence x x.us issuer.netTax
  let v := incidence x x.state issuer.netTax
  let d := u.investor.dividend
  let delta : Int := ((v.investor.dividend+v.investor.taxableGain:Nat):Int)-d-u.investor.taxableGain
  let owner := ordinaryOwner x.wages ((ISO.afterMonths x.holding.bought 12).stamp < 20251231)
    u.investor.taxableGain delta
  let p : Taxable.Dividend := ⟨⟨true,false,false,false,false,false⟩,x.holding,d,d,false,0⟩
  let result ← Taxable.dividendReturn ⟨owner,p,true⟩
  return ⟨u,v,result.qualifiedDividend,issuer,result.owner⟩

def deliver (taxBasis : Nat) (stateStock := 25000) : Outflow :=
  let b := StakeBook.mk 25000 taxBasis taxBasis (-40000) 0
  let period := Taxable.Holding.mk ⟨2023,1,1⟩ ⟨2025,12,31⟩ ⟨2026,3,15⟩ none []
  ⟨Cases.company,49000,100000,10000,b,{b with stockCost := stateStock},110000,period,true⟩

theorem old_basis (x : Outflow) (tax : Int) (b : StakeBook) :
    (incidence x b tax).investor.receivedAssetBasis = x.assetValue := rfl

end TaxLaw.Payout
