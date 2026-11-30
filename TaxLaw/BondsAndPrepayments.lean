import TaxLaw.RestorationAndSettlementFunds
import TaxLaw.Publishers
namespace TaxLaw.EntityIncomeLaw
open Lean
deriving instance Repr, ToJson, FromJson for Accounts.Redemption

/-- An election extends to all beginning holdings and later
    acquisitions until an authorized change. Run once per obligation.
    Eligibility for the substitute is determined under §454(c)(2). -/
structure DiscountBond where
    facts : Accounts.Redemption
    federalSubstituteOnly : Bool
    deriving Repr,ToJson,FromJson

def electionApplies (ca : Bool) (x : DiscountBond) :=
   x.facts.eligibleDiscountOrSubstitute && !(ca && x.federalSubstituteOnly)
def bondChoice (ca : Bool) (x : DiscountBond) :=
   if electionApplies ca x then
      if ca then Accounts.redemptionCA x.facts else Accounts.redemption x.facts
   else none

/-- Only the amount this section assigns. Other adjustments, including
    a possible accounting-method adjustment, remain separate. -/
theorem entering_discount_election (ca : Bool) (b : DiscountBond) (n : Nat) :
   bondChoice ca b=some n ↔
    let x := b.facts
    electionApplies ca b ∧ ¬x.alreadyIncludedByMethod ∧
    (x.newElection ∨ (x.previouslyElected ∧ ¬x.permittedChange)) ∧
    n=x.annualIncrease+(if ¬ca ∧ ¬x.previouslyElected ∧ x.ownedAtBeginning then x.priorIncrease else 0) := by
   cases ca <;> simp [bondChoice, Accounts.redemptionCA, Accounts.redemption] <;> grind

def oldDiscount : DiscountBond := ⟨⟨true,false,false,false,true,true,310,80⟩,false⟩

structure ShortBond where
   qualifyingPublicIssuer : Bool
   discountedNoPeriodicInterest : Bool
   fixedMaturityWithinOneYear : Bool
   paidAtMaturitySoldOrDisposed : Bool
   originalDiscount : Nat
   deriving Repr,ToJson,FromJson

/-- Timing of the original issue discount under (b), before
    provisions that independently govern the holder's accounting. -/
def shortDiscountRule (s : ShortBond) :=
   s.qualifyingPublicIssuer && s.discountedNoPeriodicInterest && s.fixedMaturityWithinOneYear
def withheldDiscount (s : ShortBond) :=
    if shortDiscountRule s && !s.paidAtMaturitySoldOrDisposed then s.originalDiscount else 0
theorem original_short_discount (s : ShortBond) (n : Nat) :
   some (withheldDiscount s)=some n ↔
   let waitForPayment := shortDiscountRule s ∧ ¬s.paidAtMaturitySoldOrDisposed
   (waitForPayment ∧ n=s.originalDiscount) ∨ (¬waitForPayment ∧ n=0) := by
   simp [withheldDiscount]; grind

structure DeferredSubscription where
   facts : Accounts.Advance
   properlyElectedWithConsent : Bool
   firstReceiptYearAndElectedByExtendedDeadline : Bool
   electionContinuesForTrade : Bool
   electionYear : Nat
   receivedForTaxYear : Nat
   permittedOtherNoncashMethod : Bool
   deriving Repr,ToJson,FromJson

def subscriptionTerms (ca dues : Bool) (x : DeferredSubscription) :=
   let elected := x.properlyElectedWithConsent || x.electionContinuesForTrade ||
          (x.firstReceiptYearAndElectedByExtendedDeadline && (!ca || x.electionYear>1960))
   { x.facts with
       accrual := x.facts.accrual || x.permittedOtherNoncashMethod,
       effectiveElectionIncludesReceipt := elected && x.receivedForTaxYear≥x.electionYear &&
          x.facts.effectiveElectionIncludesReceipt && !(ca && dues) }

def advanceIncome (ca dues : Bool) (s : DeferredSubscription) :=
   let x := subscriptionTerms ca dues s
   if Accounts.validAdvance dues x then some (Accounts.revenue ca x) else none

/-- Dues here cover the amount allocated to the current receipt.
    Dues paid before election are treated separately under §456(d). -/
theorem subscription_liability (ca dues : Bool) (s : DeferredSubscription) (n : Nat) :
    advanceIncome ca dues s=some n ↔
    let x := subscriptionTerms ca dues s
    Accounts.validAdvance dues x ∧
     let includeRemainder := (x.months≤12 ∧ x.permittedImmediateIfWithin12) ∨ x.liabilityEnds ∨
      ((ca ∧ x.lastYearInStateTax) ∨ (¬ca ∧ x.diesOrDissolves))
     (includeRemainder ∧ n=x.previouslyUnreported) ∨ (¬includeRemainder ∧ n=x.allocableNow) := by
    cases ca <;> simp [advanceIncome,Accounts.revenue,Accounts.flushBalance] <;> grind

def subscriptionExit (months : Nat) : DeferredSubscription :=
   ⟨⟨true,true,true,true,months,false,false,true,false,3000,1000⟩,
        false,true,false,2025,2025,false⟩

structure PastDues where
   wouldHaveIncludedFromPriorThree : Nat
   alreadyIncludedInPriorThree : Nat
   offsetFromAdditionalInclusion : Nat
   deriving Repr,ToJson,FromJson

/-- For a single transition-year amount, return the additional
    income and the deduction numerator in fifths of a dollar. -/
def duesAdjustment (s : PastDues) :=
   (if s.offsetFromAdditionalInclusion=0 then s.wouldHaveIncludedFromPriorThree else 0,
    if s.offsetFromAdditionalInclusion<5 then min s.wouldHaveIncludedFromPriorThree s.alreadyIncludedInPriorThree else 0)
theorem five_years_of_dues (s : PastDues) (v : Nat × Nat) :
   some (duesAdjustment s)=some v ↔
   let share := min s.alreadyIncludedInPriorThree s.wouldHaveIncludedFromPriorThree
   (s.offsetFromAdditionalInclusion=0 ∧ v=(s.wouldHaveIncludedFromPriorThree,share)) ∨
   (0<s.offsetFromAdditionalInclusion ∧ s.offsetFromAdditionalInclusion<5 ∧ v=(0,share)) ∨
   (s.offsetFromAdditionalInclusion≥5 ∧ v=(0,0)) := by
   simp [duesAdjustment]; grind
end TaxLaw.EntityIncomeLaw
