import TaxLaw.SourceReading
import TaxLaw.BusinessDays

/-! Ordinary C corporate recipient, net of amounts not dividends.
    Percentages for 2025. Holding periods are per share or homogeneous lot. -/
namespace TaxLaw.DRD
open SourceReading California Lean

def ratio (p q x : Nat) := if q == 0 then 0 else (p*x+q/2)/q

structure Holding where
  acquired : Date
  exDividend : Date
  disposedOrHeldThrough : Date
  uncountableDaysInWindow : Nat
  preferredDividendCoversOver366Days : Bool
  deriving Repr, ToJson, FromJson

def needed (foreign245A : Bool) (h : Holding) :=
  if foreign245A then 365 else if h.preferredDividendCoversOver366Days then 90 else 45

def inRange (f : Bool) (h : Holding) :=
  let ex := civilDay h.exDividend
  let n := needed f h
  let first := max (civilDay h.acquired+1) (ex-n)
  let last := min (civilDay h.disposedOrHeldThrough) (ex+n)
  (last+1)-first

def counted (f : Bool) (h : Holding) := inRange f h-h.uncountableDaysInWindow

def longEnough (f : Bool) (h : Holding) := decide (counted f h > needed f h)

def valid (f : Bool) (h : Holding) := h.acquired.valid &&
  h.exDividend.valid && h.disposedOrHeldThrough.valid &&
  h.acquired.stamp ≤ h.disposedOrHeldThrough.stamp &&
  h.uncountableDaysInWindow ≤ inRange f h

theorem risk_days (f : Bool) (h : Holding) :
    longEnough f h = true ↔ inRange f h > needed f h+h.uncountableDaysInWindow := by
  unfold longEnough; rw [decide_eq_true_eq]; unfold counted; omega

structure Stake where
  voteBP : Nat
  valueBP : Nat
  deriving Repr, ToJson, FromJson

def held (s : Stake) (bp : Nat) := s.voteBP ≥ bp && s.valueBP ≥ bp

structure Financing where
  stakeOnExDate : Stake
  fiveCorporateHoldersAggregateVoteAndValueAtLeastHalf : Bool
  portfolioDebtAverage : Nat
  averageAdjustedBasis : Nat
  deductibleInterestAllocated : Nat
  deriving Repr, ToJson, FromJson

def portfolioStock (x : Financing) :=
  !held x.stakeOnExDate 5000 && !(held x.stakeOnExDate 2000 &&
    x.fiveCorporateHoldersAggregateVoteAndValueAtLeastHalf)

/-- Dollar reduction after §246A(e). A bank's modified voting
    share, related liabilities, base period and allocations are prior facts. -/
def financed (x : Financing) (otherwise : Nat) :=
  if portfolioStock x && x.averageAdjustedBasis > 0 then
    min otherwise (min x.deductibleInterestAllocated
      (ratio x.portfolioDebtAverage x.averageAdjustedBasis otherwise))
  else 0

theorem interest_maximum (x : Financing) (before : Nat) :
    financed x before ≤ x.deductibleInterestAllocated ∧ financed x before ≤ before := by
  unfold financed; split <;> omega

def portfolio : Article "US:246A" :=
  ⟨direct (fun p : Financing × Nat => p.1.averageAdjustedBasis > 0) (fun p => financed p.1 p.2)⟩

structure Domestic where
  subjectDomesticCorporation : Bool
  notExemptREITOrDisqualifiedDistribution : Bool
  investmentCompanyRecipientSBIC : Bool
  qualifyingAffiliated243b : Bool
  voteAndValue : Stake
  financing : Financing
  holding : Holding
  dividend : Nat
  offsettingObligations : Nat
  deriving Repr, ToJson, FromJson

def basicRate (x : Stake) := if held x 2000 then 65 else 50

theorem joint_control (s : Stake) :
    basicRate s = 65 ↔ s.voteBP ≥ 2000 ∧ s.valueBP ≥ 2000 := by simp [basicRate,held]

structure Portion where
  countedDays : Nat
  percent : Nat
  beforeFinancing : Nat
  debtReduction : Nat
  available : Nat
  deriving Repr, ToJson, DecidableEq

def domestic (x : Domestic) : Portion :=
  let full := x.investmentCompanyRecipientSBIC || x.qualifyingAffiliated243b
  let pct := if full then 100 else basicRate x.voteAndValue
  let before := if x.subjectDomesticCorporation && x.notExemptREITOrDisqualifiedDistribution &&
      longEnough false x.holding then ratio pct 100 (x.dividend-x.offsettingObligations) else 0
  let used := if full then 0 else financed x.financing before
  ⟨counted false x.holding,pct,before,used,before-used⟩

def validStake (s : Stake) := s.voteBP ≤ 10000 && s.valueBP ≤ 10000
def screened (x : Domestic) := valid false x.holding && x.offsettingObligations ≤ x.dividend &&
  validStake x.voteAndValue && validStake x.financing.stakeOnExDate &&
    (x.financing.portfolioDebtAverage == 0 || x.financing.averageAdjustedBasis > 0)

def dividend : Article "US:243" := ⟨direct screened domestic⟩

structure Foreign where
  foreignNonPFIC : Bool
  usPortionEP : Nat
  denominatorEP : Nat
  dividendNetRelatedPayment : Nat
  owned : Stake
  allOutstandingStockInBothYearsAllIncomeECINo1562 : Bool
  daysEligible : Bool

def usShare (x : Foreign) :=
  if !x.daysEligible then 0
  else if x.allOutstandingStockInBothYearsAllIncomeECINo1562 then x.dividendNetRelatedPayment
  else if x.foreignNonPFIC && held x.owned 1000 then
    ratio (x.usPortionEP*basicRate x.owned) (100*x.denominatorEP) x.dividendNetRelatedPayment
  else 0

def usDividend : Article "US:245" :=
  ⟨direct (fun x => x.denominatorEP > 0 && x.usPortionEP ≤ x.denominatorEP) usShare⟩

structure Abroad where
  usShareholderDomesticCorporation : Bool
  pfic : Bool
  cfc : Bool
  hybrid : Bool
  holdingWithStatusAndRiskExclusions : Holding
  dividendNetRelatedPaymentAndIneligibleAmounts : Nat
  foreignUndistributedEarnings : Nat
  undistributedEarnings : Nat

def foreignShare (x : Abroad) :=
  if x.usShareholderDomesticCorporation && (!x.pfic || x.cfc) && !(x.hybrid && x.cfc) &&
      longEnough true x.holdingWithStatusAndRiskExclusions then
    ratio x.foreignUndistributedEarnings x.undistributedEarnings
      x.dividendNetRelatedPaymentAndIneligibleAmounts else 0

def foreignDividend : Article "US:245A" := ⟨direct (fun x => valid true x.holdingWithStatusAndRiskExclusions &&
    x.undistributedEarnings > 0 && x.foreignUndistributedEarnings ≤ x.undistributedEarnings)
  (fun x => (foreignShare x,decide (foreignShare x > 0)))⟩ -- prohibit related §901 credit/deduction

theorem hybrid_cfc (x : Abroad) (h : x.cfc = true) (p : x.hybrid = true) :
    foreignShare x = 0 := by simp [foreignShare,p,h]

end TaxLaw.DRD
