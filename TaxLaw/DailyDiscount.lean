import TaxLaw.IssueDiscount
import TaxLaw.InterestInstruments
namespace TaxLaw.Markets
open Lean SourceReading

-- §1272(a)(2)(D). "Prior" includes the spouse of each party
-- except where the pair lived apart throughout the year of lending.
structure PrivateLoan where
  naturalToNaturalOutsideBusiness : Bool
  loanAndOutstandingPrior : Nat
  relevantSpousalLoansAfterSeparateLivingTests : Nat
  principalAvoidancePurpose : Bool
def smallPersonal (p : PrivateLoan) :=
  p.naturalToNaturalOutsideBusiness && !p.principalAvoidancePurpose &&
  p.loanAndOutstandingPrior+p.relevantSpousalLoansAfterSeparateLivingTests ≤ 10000
structure Accrual where
  adjustedIssueAtPeriodStart : Nat
  normalizedPeriodYieldNumerator : Nat
  yieldDenominator : Nat
  periodInterest : Nat
  daysOwned : Nat
  periodDays : Nat
  premiumAtAcquisition : Nat
  remainingGrossOIDAtAcquisition : Nat
  alreadyIncludibleForTheseDays : Nat
  deriving Repr, ToJson, FromJson
def validAccrual (a : Accrual) :=
  a.periodDays > 0 && a.daysOwned ≤ a.periodDays && a.yieldDenominator > 0 &&
  a.premiumAtAcquisition ≤ a.remainingGrossOIDAtAcquisition
def dailyShare (a : Accrual) (holder : Bool) :=
  let spread := a.adjustedIssueAtPeriodStart*a.normalizedPeriodYieldNumerator -
                    a.periodInterest*a.yieldDenominator
  let denominator := a.periodDays*a.yieldDenominator
  if !holder || a.premiumAtAcquisition == 0 then scaled spread a.daysOwned denominator
  else
    let rest := a.remainingGrossOIDAtAcquisition
    scaled spread (a.daysOwned*(rest-a.premiumAtAcquisition)) (denominator*rest)
def newInterest (x : Accrual) := dailyShare x true-x.alreadyIncludibleForTheseDays
structure Holder where
  period : Accrual
  exemptOrSavingsOrShort : Bool
  privateLoan : Option PrivateLoan
  purchasedAboveParOrLife811b : Bool
def except1272 (q : Holder) :=
  q.exemptOrSavingsOrShort || q.purchasedAboveParOrLife811b || q.privateLoan.any smallPersonal
def annualInclusion : Article "US:1272" :=
  ⟨checked (fun q : Holder => validAccrual q.period) except1272
     (fun q => some (newInterest q.period)) (fun _ => none)
     (fun q => if except1272 q then none else some (newInterest q.period)) (by intros; rfl)⟩
def exemptAccretion : Article "US:1288" :=
  ⟨direct (fun x : Bool × Accrual => x.1 && validAccrual x.2)
    (fun x => (dailyShare x.2 false,dailyShare x.2 true))⟩
theorem already_taxable (x : Accrual) (all : dailyShare x true ≤ x.alreadyIncludibleForTheseDays) :
    newInterest x = 0 := Nat.sub_eq_zero_of_le all

-- §1286(a) purchaser, taxable fixed redemption. Allocate by relative
-- FMV on the purchase date. No inference about a retained strip.
structure Strip where
  value : Fraction
  totalPaid : Nat
  payoff : Nat
  purchaseDate : Nat
  yearsRemaining : Nat
def stripped (p : Strip) :=
  let cost := scaled p.totalPaid p.value.owned p.value.total
  (p.purchaseDate,cost,discount p.payoff (p.payoff-cost) p.yearsRemaining)
def strips : Article "US:1286" :=
  ⟨direct (fun p : Strip => p.value.valid) stripped⟩
def unregistered (r : Interest.Registration) (issueTax4701 : Bool) :=
  Interest.formBar r && !issueTax4701
def bearer : Article "US:1287" :=
  ⟨direct (fun x : Interest.Registration × Bool × Int => unregistered x.1 x.2.1 && x.2.2 > 0)
    (fun x => ({ordinary := x.2.2} : Entry))⟩
theorem issuer_tax (r : Interest.Registration) : unregistered r true = false := by
  simp [unregistered]
end TaxLaw.Markets
