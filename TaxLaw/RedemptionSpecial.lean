import TaxLaw.CrossPurchases
namespace TaxLaw.Sections
open Lean
open Payout
-- §304(b)(3)(B) is a debt carveout for a §351 transaction.
-- A renewal, extension or refinancing retains qualification.
structure Borrowed where
  under351 : Bool
  assumed : Bool
  encumbersShares : Bool
  initiallyAcquiredTheShares : Bool
  immediateLenderIsSuccessorByRefinancingRenewalOrExtension : Bool
  originatorShareSellerNo318ExceptOptions : Bool
  sellerSatisfiesFamilyWaiversAsToBoth : Bool
  dollars : Nat
def carvedDebt (p : Borrowed) :=
  p.under351 && (p.assumed || p.encumbersShares) && p.initiallyAcquiredTheShares &&
    (p.originatorShareSellerNo318ExceptOptions || p.sellerSatisfiesFamilyWaiversAsToBoth)
def countedDebt (p : Borrowed) := if carvedDebt p then 0 else p.dollars
theorem qualified_debt (x : Borrowed) (p : 0 < x.dollars) :
    countedDebt {x with immediateLenderIsSuccessorByRefinancingRenewalOrExtension := true} = countedDebt x ∧
    (countedDebt x = 0 ↔ x.under351 ∧ (x.assumed ∨ x.encumbersShares) ∧
      x.initiallyAcquiredTheShares ∧
      (x.originatorShareSellerNo318ExceptOptions ∨ x.sellerSatisfiesFamilyWaiversAsToBoth)) := by
  refine ⟨rfl,?_⟩
  simp [countedDebt,carvedDebt,and_assoc];grind

structure BankHolding where
  plannedControlTransferToQualifyingBHCInTwoYears : Bool
  incidentDistributionApartFromExcludedDebt : Bool
  recipientsVoteValue : DRD.Stake
  individualValueBP : Nat
def reliefTransaction (b : BankHolding) :=
  b.plannedControlTransferToQualifyingBHCInTwoYears &&
    b.incidentDistributionApartFromExcludedDebt && !control304 b.recipientsVoteValue
def minority (b : BankHolding) := reliefTransaction b && b.individualValueBP < 1000
def included304 (cash : Nat) (debt : Borrowed) (securities : Nat) (bhc : BankHolding) :=
  cash + countedDebt debt + if minority bhc then 0 else securities
theorem holding_company (b : BankHolding) (cash securities : Nat) (x : Borrowed) :
    Lists.read (.logic .allOf) [22,23,24] (OrdinaryBase.evidenceFor
        [(22,b.plannedControlTransferToQualifyingBHCInTwoYears),(23,b.incidentDistributionApartFromExcludedDebt),
         (24,!control304 b.recipientsVoteValue)]) = .resolved (.test (.condition (reliefTransaction b))) ∧
    included304 cash x securities b + (if carvedDebt x then x.dollars else 0) +
      (if minority b then securities else 0) = cash+x.dollars+securities ∧
    (1000 ≤ b.individualValueBP → !minority b) := by
  constructor
  · evaluate_group; simp [reliefTransaction,Bool.and_assoc]
  · simp only [included304,minority,countedDebt];grind

def intra (issuedByMember heldByOtherMember : Bool) :=
  issuedByMember && heldByOtherMember
theorem group_adjustment (a h : Bool) :
    Lists.read (.logic .allOf) [36,37]
      (OrdinaryBase.evidenceFor [(36,a),(37,h)]) = .resolved (.test (.condition (intra a h))) := by
  evaluate_group; rfl

-- §304(b)(5)(A). The attributes must be true for the
-- same period and same slice of acquirer earnings.
def earnedPortion (foreignBuyer usShareholder relatedOrTransferor accumulatedWhileHeldAndCFC : Bool)
    (dollars : Nat) :=
  if !foreignBuyer || (usShareholder && relatedOrTransferor && accumulatedWhileHeldAndCFC)
    then dollars else 0

theorem three_needed (s r whileCFC : Bool) (n : Nat) (earned : n > 0) :
    (earnedPortion true s r whileCFC n = n ↔ s ∧ r ∧ whileCFC) ∧
    earnedPortion false s r whileCFC n = n := by
  simp [earnedPortion]; grind

theorem abroad (x : RelatedSale) (f : x.foreignAcquirer)
    (more : 2*x.neitherTaxedNorCFCEarnings > x.dividendsBeforeForeignRestriction) (i : Bool) (a b n : Nat)
    (applied : related false x = .distribution i a b n) :
    a = 0 ∧ b = min x.eligibleIssuerEP x.subjectAfterLoanExceptions ∧
      earnedPortion true true true false n = 0 ∧
      noAcquirerEP false {x with dividendsBeforeForeignRestriction := 2*x.neitherTaxedNorCFCEarnings} = false := by
  simp [related,noAcquirerEP,f,more] at applied
  simp [earnedPortion,noAcquirerEP]; grind
end TaxLaw.Sections
