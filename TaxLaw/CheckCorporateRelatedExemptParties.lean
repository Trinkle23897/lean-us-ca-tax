import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.ProhibitedExemptTransactions

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace NonprofitTransactions

open EntityIncomeLaw (UnderReview PlanCategory subjectPlan)

inductive Insider where
  | creator | substantialContributor | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Relationship where
  | siblingOfWholeOrHalfBlood | spouse | ancestor | linealDescendant | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Party where
  | directly (who : Insider)
  | familyOfIndividual (who : Insider) (relationship : Relationship)
  | controlledCompany (who : Insider) (votesHeld totalVotes valueHeld totalValue : Nat)
  deriving Repr, ToJson, FromJson

def owns (isTrust : Bool) (who : Insider) :=
  who == .substantialContributor || (who == .creator && isTrust)

def principal (isTrust : Bool) : Party → Bool
  | .directly w => owns isTrust w
  | .familyOfIndividual w k => k != .other && owns isTrust w
  | .controlledCompany w votes allVotes value allValue =>
    owns isTrust w && ((allVotes > 0 && 2*votes ≥ allVotes) || (allValue > 0 && 2*value ≥ allValue))

def Interested (isTrust : Bool) (w : Insider) :=
  (isTrust ∧ w = .creator) ∨ w = .substantialContributor

def Related (isTrust : Bool) : Party → Prop
  | .directly who => Interested isTrust who
  | .familyOfIndividual who k => Interested isTrust who ∧
    k ∈ [Relationship.siblingOfWholeOrHalfBlood,.spouse,.ancestor,.linealDescendant]
  | .controlledCompany who votes count value market => Interested isTrust who ∧
    ((count ≠ 0 ∧ 100*votes ≥ 50*count) ∨ (market ≠ 0 ∧ 100*value ≥ 50*market))

theorem either_half (t : Bool) (p : Party) : principal t p ↔ Related t p := by
  cases p with
  | directly who => simp [principal,owns,Related,Interested]; grind
  | familyOfIndividual who k => cases k <;> simp [principal,owns,Related,Interested] <;> grind
  | controlledCompany w v n a b => simp [principal,owns,Related,Interested]; grind

inductive Debtor where
  | supplementalTrust
  | titleHolding23701h (allStockAcquiredBySupplementalOn : Option Nat)
  | other
  deriving Repr, ToJson, FromJson

def qualifyLease : Debtor → Bool
  | .supplementalTrust => true
  | .titleHolding23701h d => d.any (· < 19610101)
  | .other => false

inductive Lending where
  | regular (principal : Nat)
  | realEstate (borrower : Debtor) (leaseDate debtDate : Nat)
      (connectedToProperty neededToPerformLease : Bool) (principal : Nat)
  | plan (borrowingTrust23701n sameSupplementalPlan : Bool)
      (principal toMake earlierInduced laterInducedForeseeable : Nat)
  deriving Repr, ToJson, FromJson

def counted (lenderN : Bool) : Lending → Nat
  | .regular n => n
  | .realEstate m lease date connected needed n =>
      EntityIncomeLaw.indebtedness (.realty (qualifyLease m) lease date connected needed n)
  | .plan b same n a e f => EntityIncomeLaw.indebtedness (.trusts (lenderN && b && same) n a e f)

def ChargeablePrincipal (lenderN : Bool) (q : Lending) (amount : Nat) :=
  match q with
  | .regular n => amount = n
  | .realEstate m lease date connected needed n =>
    let holder := m = Debtor.supplementalTrust ∨
       ∃ d, m = Debtor.titleHolding23701h (some d) ∧ d < 19610101
    let old := holder ∧ lease < 19610101 ∧
      ((date < 19610101 ∧ connected) ∨ (19610101 ≤ date ∧ needed))
    (old ∧ amount = 0) ∨ (¬old ∧ amount = n)
  | .plan other same n a e f =>
    (lenderN ∧ other ∧ same → amount = min n (a+e+f)) ∧
    (¬lenderN ∨ ¬other ∨ ¬same → amount = n)

theorem lease_or_plan (lender : Bool) (q : Lending) (a : Nat) :
    counted lender q = a ↔ ChargeablePrincipal lender q a := by
  cases q with
  | regular => exact eq_comm
  | plan => simp [ChargeablePrincipal,counted,EntityIncomeLaw.indebtedness]; grind
  | realEstate m lease date related needed n =>
    have h : qualifyLease m ↔ m = .supplementalTrust ∨
        ∃ d, m = .titleHolding23701h (some d) ∧ d < 19610101 := by
      cases m with
      | titleHolding23701h d => cases d <;> simp [qualifyLease]
      | supplementalTrust | other => simp [qualifyLease]
    simp [ChargeablePrincipal,counted,EntityIncomeLaw.indebtedness,h]
    grind

def subject := established "" EntityIncomeLaw.who_is_examined (EntityIncomeLaw.religiousTrust true)

end NonprofitTransactions
end TaxLaw.CheckCorporate
