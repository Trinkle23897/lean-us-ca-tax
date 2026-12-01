import TaxLaw.CheckCorporateRetailFindings

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace Publisher

inductive Cost where
  | establishCirculation | maintainCirculation | increaseCirculation | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Expenses where
  purpose : Cost
  newspaperMagazineOrOtherPeriodical : Bool
  landOrDepreciablePurchase : Bool
  circulationAcquiredThroughPublisherBusinessPurchase : Bool
  paidOrIncurredCents : Nat
  chargeableToCapitalByFTBRulesCents : Nat
  earlierBindingElection : Bool
  appliedToRevoke : Bool
  permissionGrantedByFTB : Bool
  revocationConditionsSatisfied : Bool
  newElectionInAccordWithRegulations : Bool
  deriving Repr, ToJson, FromJson

structure Treatment where
  deductibleUnder24364Cents : Nat
  capitalizedByThisElectionCents : Nat
  electionBindingNextYear : Bool
  deriving Repr, DecidableEq, ToJson

def accounting (p : Expenses) : Option Treatment :=
  let binding := p.newElectionInAccordWithRegulations ||
    (p.earlierBindingElection && !(p.appliedToRevoke && p.permissionGrantedByFTB && p.revocationConditionsSatisfied))
  if p.purpose == .other || !p.newspaperMagazineOrOtherPeriodical || p.landOrDepreciablePurchase ||
      p.circulationAcquiredThroughPublisherBusinessPurchase then some ⟨0,0,binding⟩
  else if binding && p.chargeableToCapitalByFTBRulesCents > p.paidOrIncurredCents then none
  else
    let capitalized := if binding then p.chargeableToCapitalByFTBRulesCents else 0
    some ⟨p.paidOrIncurredCents - capitalized, capitalized, binding⟩

def Eligible (p : Expenses) :=
  p.purpose ≠ .other ∧ p.newspaperMagazineOrOtherPeriodical ∧ ¬p.landOrDepreciablePurchase ∧
    ¬p.circulationAcquiredThroughPublisherBusinessPurchase

def Elected (p : Expenses) :=
  p.newElectionInAccordWithRegulations ∨ (p.earlierBindingElection ∧
    (¬p.appliedToRevoke ∨ ¬p.permissionGrantedByFTB ∨ ¬p.revocationConditionsSatisfied))

theorem whole_portion_or_none (p : Expenses) (v : Treatment) :
    accounting p = some v ↔ (v.electionBindingNextYear ↔ Elected p) ∧
    (Eligible p → v.deductibleUnder24364Cents + v.capitalizedByThisElectionCents = p.paidOrIncurredCents ∧
      (Elected p → v.capitalizedByThisElectionCents = p.chargeableToCapitalByFTBRulesCents) ∧
      (¬Elected p → v.capitalizedByThisElectionCents = 0)) ∧
    (¬Eligible p → v.deductibleUnder24364Cents = 0 ∧ v.capitalizedByThisElectionCents = 0) := by
  cases v
  simp [accounting, Eligible, Elected]
  grind

def publisher : Expenses := ⟨.increaseCirculation,true,false,false,120000,60000,true,true,true,false,false⟩

def circulation := established "应资本化部分超过合格支出总额" whole_portion_or_none publisher

theorem conditions_of_revocation :
    accounting publisher = some ⟨60000,60000,true⟩ ∧
    accounting {publisher with revocationConditionsSatisfied := true} = some ⟨120000,0,false⟩ := by
  decide +kernel

end Publisher
end TaxLaw.CheckCorporate
