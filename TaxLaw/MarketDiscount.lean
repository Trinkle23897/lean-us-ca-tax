import TaxLaw.DailyDiscount
namespace TaxLaw.Markets
open Lean SourceReading

-- Single premium-free, fixed-principal market discount instrument.
-- With OID use revised issue price for the spread, full redemption
-- for the de minimis test. Older reorganizations need separate rules.
structure DiscountBond where
  redemption : Nat
  revisedWhenOriginalDiscount : Option Nat
  purchaseBasis : Nat
  completeYearsRemaining : Nat
  originalIssueWithoutException : Bool
  shortSavingsOr453B : Bool
  taxExempt : Bool
  currentInclusionElection : Bool
  deriving Repr, ToJson, FromJson
def marketSpread (p : DiscountBond) :=
  if p.originalIssueWithoutException || p.shortSavingsOr453B then 0 else
    discount p.redemption (p.revisedWhenOriginalDiscount.getD p.redemption-p.purchaseBasis)
      p.completeYearsRemaining
def coveredDiscount : Article "US:1278" :=
  ⟨direct (fun p => marketSpread p > 0)
    (fun p => (marketSpread p,p.currentInclusionElection,!p.taxExempt && !p.currentInclusionElection))⟩

structure Recovery where
  accrued : Nat
  usedOnPriorPrincipalPayments : Nat
  principalPaymentOrGain : Nat
  exemptFromDeemedInterest : Bool
  deriving Repr, ToJson, FromJson
def accruedNow (x : Recovery) :=
  min x.principalPaymentOrGain (x.accrued-x.usedOnPriorPrincipalPayments)
def recoupDiscount : Article "US:1276" :=
  ⟨direct (fun x : DiscountBond × Recovery =>
       marketSpread x.1 > 0 && !x.1.currentInclusionElection && x.2.accrued ≤ marketSpread x.1)
   (fun x => (accruedNow x.2,!x.2.exemptFromDeemedInterest))⟩
theorem principal_counts_once (p : Recovery) (h : p.usedOnPriorPrincipalPayments ≤ p.accrued) :
    accruedNow p+p.usedOnPriorPrincipalPayments ≤ p.accrued := by
  unfold accruedNow; omega

-- Total interest available before other deduction limits. A release
-- on net income draws only on the opening carryover.
inductive EndStatus where
  | held | sold | nonrecognition (gain : Nat)
  deriving Repr, ToJson, FromJson
structure InterestLimit where
  financing : Nat
  includible : Nat
  accrualSubjectToDeferral : Nat
  carryIn : Nat
  electReleaseAgainstIncome : Bool
  status : EndStatus
  deriving Repr, ToJson, FromJson
structure InterestResult where
  availableNow : Nat
  deferredNow : Nat
  drawn : Nat
  remainder : Nat
  deriving DecidableEq, Repr, ToJson
def release (unused : Nat) : EndStatus → Nat
  | .held => 0
  | .sold => unused
  | .nonrecognition recognized => min recognized unused
def interestTiming (q : InterestLimit) : InterestResult :=
  let defer := min (q.financing-q.includible) q.accrualSubjectToDeferral
  let applied := if q.electReleaseAgainstIncome then min q.carryIn (q.includible-q.financing) else 0
  let unused := q.carryIn-applied+defer
  let other := release unused q.status
  ⟨q.financing-defer+applied+other,defer,applied+other,unused-other⟩
def financedBond : Article "US:1277" :=
  ⟨direct (fun x : DiscountBond × InterestLimit =>
    marketSpread x.1 > 0 && !x.1.currentInclusionElection && !x.1.taxExempt)
    (fun x => interestTiming x.2)⟩
theorem expense_conservation (q : InterestLimit) :
    (interestTiming q).availableNow+(interestTiming q).remainder = q.financing+q.carryIn := by
  cases s : q.status <;> simp only [interestTiming,s,release] <;> split <;> omega
end TaxLaw.Markets
