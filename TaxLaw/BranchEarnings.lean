import TaxLaw.Treaty
import TaxLaw.CompanyChecks
namespace TaxLaw.International
open Lean SourceReading

structure PriorYear where
  ecep : Int
  dividendEquivalent : Nat
  deriving Repr, ToJson, FromJson
structure NetEquity where
  after1986 : List PriorYear
  currentEligibleEarnings : Int
  netEquityAtStart : Int
  netEquityAtEnd : Int
  allocableInterest : Nat
  actualBranchInterest : Nat
  qualifiedResidentAndIncomeTreaty : Bool
  branchRateBP : Nat
  applicableExcessInterestRateBP : Nat
  deriving Repr, ToJson, FromJson
def accumulated (q : NetEquity) :=
  ((q.after1986.map (fun y => y.ecep - (y.dividendEquivalent:Int))).sum : Int).toNat
def equityChange (q : NetEquity) := q.netEquityAtEnd-q.netEquityAtStart
def adjustment884 (e : Int) (old : Nat) (change : Int) :=
  (e+min (old:Int) (-change)).toNat
def equivalent884 (q : NetEquity) :=
  adjustment884 q.currentEligibleEarnings (accumulated q) (equityChange q)
def rateBranch (p : NetEquity) := if p.qualifiedResidentAndIncomeTreaty then p.branchRateBP else 3000

structure BranchDuties where
  priorPool : Nat
  increaseInEquity : Int
  dividendEquivalent : Nat
  profitsTaxCents : Nat
  excessInterest : Nat
  excessTaxCents : Nat
  deriving DecidableEq, Repr, ToJson
def branchTaxes (x : NetEquity) : BranchDuties :=
  let d := equivalent884 x
  let i := x.allocableInterest-x.actualBranchInterest
  ⟨accumulated x,equityChange x,d,Withheld.cents d (rateBranch x),i,
    Withheld.cents i x.applicableExcessInterestRateBP⟩
def additionalProfits : Article "US:884" :=
  ⟨direct (fun v => v.branchRateBP ≤ 3000 && v.applicableExcessInterestRateBP ≤ 3000)
      branchTaxes⟩
theorem equity_clamped (e : Int) (old : Nat) (change : Int) :
    adjustment884 e old change ≤ (e + old).toNat ∧
    (change ≥ e → adjustment884 e old change = 0) := by unfold adjustment884; omega

structure ForeignProfit where
  ordinaryECIGross : Nat
  deductionsDirectAndAllocated : Nat
  allowedCharity : Nat
  trueAccurateTimelyReturn : Bool
  deriving Repr, ToJson, FromJson
def taxableECI (q : ForeignProfit) (propertyGain : Int) (deductibleState : Nat) :=
  ((q.ordinaryECIGross:Int)+propertyGain -
   (if q.trueAccurateTimelyReturn then q.deductionsDirectAndAllocated + q.allowedCharity + deductibleState else 0 : Nat)).toNat
def taxedBranches : Article "US:882" :=
  ⟨direct (fun x : Bool × ForeignProfit × Int × Nat => x.1)
   (fun x => California.Equity.federal1120 (taxableECI x.2.1 x.2.2.1 x.2.2.2))⟩

-- Passive corporate investor; the *stock* itself is sold. This
-- disposition passes §1445(b)(6) for a traded class independently
-- of gain recognition under §897. Verify the class and certificates.
structure RealShare where
  seller : Interest
  amountRealized : Nat
  costAndExpenses : Nat
  noOtherECIOrExemptions : Bool
  deriving Repr, ToJson, FromJson
def taxableShareGain (t : RealShare) :=
  if taxable897 t.seller then t.amountRealized-t.costAndExpenses else 0
def shareHeld (t : RealShare) :=
  if taxable897 t.seller && !t.seller.regularlyTradedClass then 15*t.amountRealized else 0
def shareSold (bp : Nat) (reit traded : Bool) : RealShare :=
  ⟨⟨false,true,[⟨500000,0,500000⟩],true,false,traded,reit,⟨bp,10000⟩,false,false⟩,300000,220000,true⟩
theorem reporting_independent :
    taxableShareGain (shareSold 500 false true) = 0 ∧
    taxableShareGain (shareSold 501 false true) = 80000 ∧
    shareHeld (shareSold 501 false true) = 0 ∧
    shareHeld (shareSold 500 false false) = 4500000 ∧
    taxableShareGain (shareSold 501 true true) = 0 := by decide +kernel
end TaxLaw.International
