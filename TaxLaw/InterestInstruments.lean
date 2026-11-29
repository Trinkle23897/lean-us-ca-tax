import TaxLaw.HomeFinance

/-! Statutory filters before other timing, basis, allocation and
    jurisdictional restrictions. Sums represent reviewed accrued
    amounts in a common monetary unit. Original issue discount (OID)
    is allocated daily under the stated §1272 rules. -/
namespace TaxLaw.Interest
open Lean

inductive Use where
  | activeNonemployee | investment | passive | residence | student221
  | estate6163 | eligibleCar | employee | privateUse
  deriving DecidableEq

def ordinaryInterest (corporation : Bool) (u : Use) (amount : Nat) :=
  if !corporation && (u == .employee || u == .privateUse) then 0 else amount

/-- §163(b). Product numerator has denominator 200 = 12 / 6%.
    Classification as interest alone does not make it deductible. -/
structure Installment where
  personalPropertyOr170SchoolForItsStudent : Bool
  contractInInstallments : Bool
  carryingChargesSeparate : Bool
  ascertainableInterestCharge : Bool
  firstOfMonthUnpaid : List Nat
  annualCharges : Nat

def impute (x : Installment) : Option Nat :=
  if x.personalPropertyOr170SchoolForItsStudent && x.contractInInstallments &&
      x.carryingChargesSeparate && !x.ascertainableInterestCharge &&
      x.firstOfMonthUnpaid.length ≤ 12 then
    some (min (200*x.annualCharges) x.firstOfMonthUnpaid.sum)
  else none

def groundRent (redeemable annualOrPeriodic : Bool) (paid redemption : Nat) :=
  if redeemable && annualOrPeriodic then paid-redemption else 0

def reduceForCertificate (before creditIgnoring26 : Nat) := before-creditIgnoring26

def taxDebt (estate6166Extension reportable6662AWithMissingDisclosure : Bool) (under6601 : Nat) :=
  if estate6166Extension || reportable6662AWithMissingDisclosure then 0 else under6601

theorem no_personal_recovery (x : Installment) (y c : Nat) (imputed : impute x = some y) :
    y ≤ 200*x.annualCharges ∧ ordinaryInterest false .privateUse y = 0 ∧
    groundRent true true c c = 0 ∧ taxDebt true false c = 0 ∧
    reduceForCertificate y c + min y c = y := by
  simp [impute] at imputed
  simp [ordinaryInterest,groundRent,taxDebt,reduceForCertificate]
  omega

structure Registration where
  naturalPersonIssuer : Bool
  publicType : Bool
  overOneYearAtIssue : Bool
  avoidanceTypeIssuedAfterRule : Bool
  registeredIncludingBookEntry : Bool

def needsRegistration (p : Registration) :=
  !p.naturalPersonIssuer && ((p.publicType && p.overOneYearAtIssue) || p.avoidanceTypeIssuedAfterRule)

def formBar (p : Registration) := needsRegistration p && !p.registeredIncludingBookEntry

theorem registration_override (p : Registration) :
    (p.naturalPersonIssuer = true → formBar p = false) ∧
    (p.avoidanceTypeIssuedAfterRule = true →
       (formBar p = true ↔ p.naturalPersonIssuer = false ∧ p.registeredIncludingBookEntry = false)) := by
  simp [formBar,needsRegistration]; grind

structure EquityPayment where
  corporateObligation : Bool
  issuerOrRelatedShares : Bool
  thirdPartySharesHeldByIssuerOrRelated : Bool
  substantialConversionOrValueReferenceMandatoryOrIssuerOption : Bool
  substantialHolderOptionCertain : Bool
  reasonablyExpectedEquivalentArrangement : Bool
  dealerOrRelatedIssuesOnDealerInventory : Bool

def equityBar (q : EquityPayment) :=
  q.corporateObligation && (q.issuerOrRelatedShares ||
    (q.thirdPartySharesHeldByIssuerOrRelated && !q.dealerOrRelatedIssuesOnDealerInventory)) &&
    (q.substantialConversionOrValueReferenceMandatoryOrIssuerOption ||
      q.substantialHolderOptionCertain || q.reasonablyExpectedEquivalentArrangement)

def equityInterest (q : EquityPayment) (claimed basis : Nat) :=
  if equityBar q then (0, if q.issuerOrRelatedShares then basis else basis+claimed)
  else (claimed,basis)

theorem basis_instead (q : EquityPayment) (interest basis : Nat)
    (outside : q.issuerOrRelatedShares = false) :
    (equityInterest q interest basis).1 + (equityInterest q interest basis).2 = interest+basis ∧
    (q.dealerOrRelatedIssuesOnDealerInventory = true → equityInterest q interest basis = (interest,basis)) := by
  simp [equityInterest,equityBar,outside]; grind

/-- §163(e),(i). Rates are basis points. Supplied tests are for
    accrual periods ending strictly after the fifth anniversary.
    Payments dated at their latest permitted date. A new related
    obligation is valued when paid in cash/other qualifying property. -/
structure Period where
  incomeToClose : Nat
  interestToClose : Nat
  deriving Repr, ToJson, FromJson

structure Yield where
  termOverFive : Bool
  afterFive : List Period
  issuePrice : Nat
  benchmark : Nat
  toMaturity : Nat
  totalReturn : Nat
  discount : Nat
  deriving Repr, ToJson, FromJson

def significant (q : Yield) := q.afterFive.any (fun p =>
  decide (10000*p.incomeToClose > 10000*p.interestToClose + q.issuePrice*q.toMaturity))

def highYield (q : Yield) :=
  q.termOverFive && q.toMaturity ≥ q.benchmark+500 && significant q

def disqualifiedYield (q : Yield) := q.toMaturity - (q.benchmark+600)

def prohibitedNumerator (q : Yield) :=
  min (q.discount*q.toMaturity) (q.totalReturn*disqualifiedYield q)

theorem high_yield_gap (q : Yield) (lo : q.benchmark+500 ≤ q.toMaturity)
    (hi : q.toMaturity ≤ q.benchmark+600) (term : q.termOverFive) (h : significant q) :
    highYield q = true ∧ prohibitedNumerator q = 0 := by
  have zero : disqualifiedYield q = 0 := by unfold disqualifiedYield; omega
  simp [highYield,lo,term,h,zero,prohibitedNumerator]

def suspendedExchange (stamp : Nat)
    (sameIssuerNonAHYDOOrExemptPredecessor contingent871 related108 administrativeExtension : Bool) :=
  ((20080901 ≤ stamp && stamp ≤ 20091231) || administrativeExtension) &&
    sameIssuerNonAHYDOOrExemptPredecessor && !contingent871 && !related108

/-- Tax dividend-equivalent portion only for §§243,245,246,246A. -/
def dividendEquivalent (corporateRecipient : Bool) (includibleDisqualified deemedDividend : Nat) :=
  if corporateRecipient then min includibleDisqualified deemedDividend else 0

inductive HolderType where
  | ordinary
  | relatedForeign (effectivelyConnected noTreatyRelief : Bool)
  | relatedCfcOrPfic (us958aInclusions : Nat)
  deriving Repr, ToJson, FromJson

def beforePayment (p : HolderType) (unpaid : Nat) :=
  match p with
  | .ordinary => unpaid
  | .relatedForeign e t => if e && t then unpaid else 0
  | .relatedCfcOrPfic n => min n unpaid

structure Discount where
  instrument1275OutsideNaturalLoanException : Bool
  currentDailyPortions : List Nat
  priorDeferred : Nat
  /-- Current permanently disallowed portion allocated from §163(e)(5)(C).
      The other fields have already applied any prior disqualification. -/
  disqualifiedNow : Nat
  paidAgainstEligible : Nat
  holder : HolderType
  shortCash1283 : Bool
  highYieldNonSNotSuspended : Bool
  deriving Repr, ToJson, FromJson

structure OriginalDiscount where
  permanentlyDenied : Nat
  timingAllowed : Nat
  deferred : Nat
  deriving DecidableEq, Repr, ToJson

def discountApplies (x : Discount) :=
  x.instrument1275OutsideNaturalLoanException &&
    x.disqualifiedNow ≤ x.currentDailyPortions.sum &&
    (x.highYieldNonSNotSuspended || x.disqualifiedNow == 0)

def accrual (x : Discount) : OriginalDiscount :=
  let gross := x.priorDeferred+x.currentDailyPortions.sum
  let denied := min gross x.disqualifiedNow
  let left := gross-denied
  let paid := min left x.paidAgainstEligible
  let unpaid := left-paid
  let early := if x.shortCash1283 || x.highYieldNonSNotSuspended then 0
    else beforePayment x.holder unpaid
  ⟨denied,paid+early,unpaid-early⟩

private theorem notMore (h : HolderType) (n : Nat) : beforePayment h n ≤ n := by
  cases h <;> simp [beforePayment] <;> grind

theorem issuer_partition (x : Discount) :
    let y := accrual x
    y.permanentlyDenied+y.timingAllowed+y.deferred = x.priorDeferred+x.currentDailyPortions.sum ∧
    (x.highYieldNonSNotSuspended = true → y.timingAllowed ≤ x.paidAgainstEligible) := by
  let gross := x.priorDeferred+x.currentDailyPortions.sum
  let eligible := gross-min gross x.disqualifiedNow
  have small := notMore x.holder (eligible - min eligible x.paidAgainstEligible)
  dsimp only [gross,eligible] at small
  simp only [accrual]
  split <;> simp_all <;> omega

/-- RTC §§17224,24344.5. Catch-up is the reviewed signed federal
    minus California difference for tax years beginning before 1987. -/
structure DebtPeriod where
  start : Nat
  issued : Nat
  disposedThisYear : Bool
  pastDisposition : Bool
  federalPortions : Nat
  before1987Difference : Int

def catchUp (p : DebtPeriod) := p.disposedThisYear && p.issued > 19841231

def stateDiscount (p : DebtPeriod) :=
  (p.federalPortions : Int) + if catchUp p then p.before1987Difference else 0

/-- §24344(b) nonapportioned interest and dividend income is entered
    after §§24402,24411. §24344(c) separately permits a foreign offset. -/
def directOffset (expense apportionedInterest otherInterestDividends : Nat) :=
  min (expense-apportionedInterest) otherInterestDividends

def apportionedExpense (expense apportionedInterest otherInterestDividends : Nat) :=
  min expense apportionedInterest + (expense-apportionedInterest-otherInterestDividends)

def foreignOffset (year eligibleAmount deductionBps : Nat) :=
  if year < 1997 then eligibleAmount else
    (eligibleAmount * min deductionBps 10000 + 5000) / 10000

theorem expense_offset (n a b : Nat) :
    apportionedExpense n a b + directOffset n a b = n ∧ directOffset n a b ≤ b := by
  unfold apportionedExpense directOffset; omega

end TaxLaw.Interest
