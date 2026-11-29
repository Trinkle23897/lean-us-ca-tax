import TaxLaw.ShortMaturity
namespace TaxLaw.Markets
open Lean SourceReading
open California (Date)

-- One secondary purchase of a long fixed taxable corporate bond
-- with one principal payment. Carry each prior inclusion in basis.
def completeYears (a b : Date) :=
  let n := b.year-a.year
  if (ISO.afterMonths a (12*n)).stamp ≤ b.stamp then n else n-1
structure DebtSale where
  person : Personal.Input
  acquired : Date
  maturity : Date
  sold : Date
  priceExInterest : Nat
  maturityAmount : Nat
  purchaseCost : Nat
  adjustedIssueIfOID : Option Nat
  priorIncludedOID : Nat
  thisYearOIDPeriod : Option Accrual
  separatelyTaxableCoupon : Nat
  currentMarketElection : Bool
  ordinaryTaxableCorporateBondWithOnePrincipalAndNoOtherRules : Bool
  deriving Repr, ToJson, FromJson
def terms (q : DebtSale) : DiscountBond :=
  ⟨q.maturityAmount,q.adjustedIssueIfOID,q.purchaseCost,completeYears q.acquired q.maturity,
    false,false,false,q.currentMarketElection⟩
def ratable (q : DebtSale) (stop : Date) :=
  overDays (marketSpread (terms q)) q.acquired stop q.maturity
def openingInterest (q : DebtSale) :=
  q.priorIncludedOID + if q.currentMarketElection then ratable q ⟨2024,12,31⟩ else 0
def annualOID (q : DebtSale) := (q.thisYearOIDPeriod.map newInterest).getD 0

structure Instruments where
  discountBeingAccrued : Nat
  marketThroughSale : Nat
  priorBasisIncrease : Nat
  annualOriginal : Nat
  adjustedAtSale : Nat
  marketInterestThisYear : Nat
  income : Entry
  deriving DecidableEq, Repr, ToJson

def debtStatement (p : DebtSale) : Instruments :=
  let old := openingInterest p
  let now := ratable p p.sold
  let before := p.purchaseCost+old+annualOID p
  let elect := if p.currentMarketElection then now-(old-p.priorIncludedOID) else 0
  let due := if p.currentMarketElection then 0 else accruedNow ⟨now,0,p.priceExInterest-before,false⟩
  let adjusted := before+elect
  let profit := (p.priceExInterest:Int)-adjusted-due
  let item := {categorized (laterYear p.acquired p.sold) profit with
    interest := ↑(p.separatelyTaxableCoupon+annualOID p+elect+due)}
  ⟨marketSpread (terms p),now,old,annualOID p,adjusted,elect+due,item⟩

theorem interest_plus_net_gain (q : DebtSale) :
    (debtStatement q).income.net+openingInterest q =
    (q.separatelyTaxableCoupon:Int)+q.priceExInterest-q.purchaseCost := by
  simp only [debtStatement,Entry.net,categorized]; grind

def validatedOriginal (p : DebtSale) :=
  match p.adjustedIssueIfOID,p.thisYearOIDPeriod with
  | none,none => p.priorIncludedOID == 0
  | some n,some period =>
    validAccrual period && n < p.maturityAmount &&
    period.premiumAtAcquisition == p.purchaseCost-n &&
    period.remainingGrossOIDAtAcquisition == p.maturityAmount-n &&
    p.priorIncludedOID+newInterest period ≤ p.maturityAmount-max n p.purchaseCost
  | _,_ => false
structure DebtTaxes where
  allocation : Instruments
  owner : Personal.Output
  deriving Repr, ToJson
def sellDebt (q : DebtSale) : Except String DebtTaxes := do
  if !q.ordinaryTaxableCorporateBondWithOnePrincipalAndNoOtherRules ||
    !possible q.acquired q.sold || !q.sold.valid2025 || !q.maturity.valid ||
    q.sold.stamp > q.maturity.stamp || q.acquired.stamp ≥ q.maturity.stamp ||
    q.purchaseCost > q.maturityAmount || !validatedOriginal q then
    throw "Verify a single secondary purchase, no premium above par, ratable market discount, prior income, one current yield period and matching state basis. Exclude calls, strips, short issues, partial payments, borrowings and special elections."
  let r := debtStatement q
  return ⟨r,← passive q.person (dual r.income r.income)⟩
def soldDiscount (cost : Nat) (current := false) : DebtSale :=
  ⟨pay 205000,⟨2023,1,10⟩,⟨2027,1,10⟩,⟨2025,1,11⟩,101000,100000,cost,
    none,0,none,4000,current,true⟩
def soldWithPremium (buy : Nat) : DebtSale :=
  let a : Accrual := ⟨100000,10,100,0,365,365,buy-100000,21000,0⟩
  ⟨pay 205000,⟨2024,12,31⟩,⟨2026,12,31⟩,⟨2025,12,31⟩,110000,121000,buy,
    some 100000,0,some a,0,false,true⟩

theorem market_boundary :
    (debtStatement (soldDiscount 99001)).marketInterestThisYear = 0 ∧
    (debtStatement (soldDiscount 99000)).marketInterestThisYear = 501 ∧
    (debtStatement (soldWithPremium 107000)).annualOriginal = 6667 := by decide +kernel

end TaxLaw.Markets
