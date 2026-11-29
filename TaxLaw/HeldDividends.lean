import TaxLaw.MortgageHolder
import TaxLaw.CompanyChecks

namespace TaxLaw.HeldCompany
open SourceReading Lean

inductive Kind where
  | regular | publicFund | privateRIC
  deriving Repr, ToJson, FromJson, DecidableEq
structure Divisor where
  type : Kind
  amount316 : Nat
  proRataWithoutPreference : Bool
  onlyAdministrativeSavings : Bool
  initialInvestment : Nat
  deriving Repr, ToJson, FromJson

def eligibleDividend (q : Divisor) :=
  q.proRataWithoutPreference || q.type == .publicFund ||
    (q.type == .privateRIC && q.onlyAdministrativeSavings && q.initialInvestment ≥ 10000000)
def deductibleDistribution (q : Divisor) := if eligibleDividend q then q.amount316 else 0
def approved : Article "US:562" := ⟨direct (fun _ => true) deductibleDistribution⟩

structure Consent where
  ownerLastDayEligibleStock : Bool
  consentFiledWithReturn : Bool
  specifiedAmount : Nat
  withholdingRequired : Nat
  remittedWithConsent : Nat
  amountQualifyingIfCombinedCashAndConsents : Nat
  deriving Repr, ToJson, FromJson

def consentAmount (x : Consent) :=
  if x.ownerLastDayEligibleStock && x.consentFiledWithReturn &&
      x.withholdingRequired ≤ x.remittedWithConsent
  then min x.specifiedAmount x.amountQualifyingIfCombinedCashAndConsents else 0
def deemedConsent : Article "US:565" :=
  ⟨direct (fun _ => true) (fun s =>
    (consentAmount s,"deemed cash then capital contribution at year end; credit required remittance"))⟩

structure PaidYear where
  amount545 : Int
  paidNoCarry : Nat
  deriving Repr, ToJson, FromJson
def unused (a : PaidYear) := ((a.paidNoCarry:Int)-a.amount545).toNat
def deficit (a : PaidYear) := (a.amount545-a.paidNoCarry).toNat
def carried (recent older : PaidYear) := unused recent + (unused older - deficit recent)
def personalCarry : Article "US:564" :=
  ⟨direct (fun _ => true) (fun q : PaidYear × PaidYear => carried q.1 q.2)⟩

structure Dividends where
  cashThisYear : Divisor
  consent : Consent
  eligibleFollowingPayment : Nat
  followingDate : California.Date
  electionPHC : Nat
  firstPrior : PaidYear
  secondPrior : PaidYear
  deriving Repr, ToJson, FromJson
def following (s : Dividends) :=
  if s.followingDate.valid && s.followingDate.year == 2026 && s.followingDate.stamp ≤ 20260415
  then s.eligibleFollowingPayment else 0
def yearAmount (s : Dividends) := deductibleDistribution s.cashThisYear+consentAmount s.consent

-- Ordinary PHCs with no consent in the post-year 20% computation.
def phcFollowing (s : Dividends) (undistributed : Nat) :=
  min (min (following s) s.electionPHC) (min undistributed (deductibleDistribution s.cashThisYear/5))
def carryAmount (s : Dividends) := carried s.firstPrior s.secondPrior
def beforeFollowing (s : Dividends) (net545 : Int) :=
  (net545-yearAmount s-carryAmount s).toNat
def afterPHC (s : Dividends) (income : Int) := phcFollowing s (beforeFollowing s income)
def forRent (s : Dividends) (income : Int) := yearAmount s+afterPHC s income
def for545 (s : Dividends) (income : Int) := forRent s income + carryAmount s
def for535 (s : Dividends) := yearAmount s+following s
def dividendsPaid : Article "US:561" :=
  ⟨direct (fun _ => true) (fun q : Dividends × Int => (for535 q.1,for545 q.1 q.2))⟩
def postYear : Article "US:563" :=
  ⟨direct (fun _ => true) (fun q : Dividends × Int => (following q.1,afterPHC q.1 q.2))⟩

theorem phc_dividend_limits (s : Dividends) (n : Nat) :
    phcFollowing s n ≤ n ∧ phcFollowing s n ≤ following s ∧
    5*phcFollowing s n ≤ deductibleDistribution s.cashThisYear := by
  unfold phcFollowing; omega
theorem intervening_deficit (recent older : PaidYear) (h : unused older ≤ deficit recent) :
    carried recent older = unused recent := by unfold carried; omega
theorem missing_withholding (x : Consent) (h : x.remittedWithConsent < x.withholdingRequired) :
    consentAmount x = 0 := by simp [consentAmount]; omega

structure PHCDetermination where
  taxEstablished : Bool
  fraudOrWillfulNonfiling : Bool
  dayOfPayment : Nat
  paidBeforeFiling : Bool
  claimDay : Nat
  qualifyingAmount : Nat
def deficiencyAmount (d : PHCDetermination) :=
  if d.taxEstablished && !d.fraudOrWillfulNonfiling && d.paidBeforeFiling &&
      d.dayOfPayment ≤ 90 && d.dayOfPayment ≤ d.claimDay && d.claimDay ≤ 120
  then d.qualifyingAmount else 0
def refund547 : Article "US:547" :=
  ⟨direct PHCDetermination.taxEstablished (fun d =>
      (deficiencyAmount d,"as of claim, for §541 charge only, not interest or penalties"))⟩
end TaxLaw.HeldCompany
