import TaxLaw.PteError
namespace TaxLaw.PteLedger
open Lean
open Quoted
open Portion PassThrough

theorem half_paid (prior paid : Nat) :
    interpret (.percentage ⟨.digits 50 0,""⟩) (some true) (observed 1 2 prior) =
      component 50 100 prior ∧
    (100*paid ≥ required prior ↔ paid ≥ 1000 ∧ paid ≥ (prior+1)/2) :=
  ⟨scalar (by decide) rfl (by decide) rfl,by unfold required; omega⟩

theorem later_reduction (gap qni : Nat) (m : Share) (net : qni > 0) :
    let s := consentingAmount m
    let c := StateOwner.credit gap qni m
    interpret (.percentage ⟨.digits 93 1,""⟩) (some true) (observed 93 1000 s) = component 93 1000 s ∧
    interpret (.percentage ⟨.digits 125 1,""⟩) (some true) (observed 1 8 (gap*s)) =
      component 125 1000 (gap*s) ∧
    c.allowable = rounded 93 1000 s - (gap*s+400*qni)/(8*100*qni) := by
  refine ⟨scalar (by decide) rfl (by decide) rfl,scalar (by decide) rfl (by decide) rfl,?_⟩
  simp [StateOwner.credit,StateOwner.reduction,StateOwner.amount,rounded,show qni ≠ 0 by omega]

theorem next_entity (e : EntityElection) : entityEligible e ↔
    e.doingBusiness ∧ e.returnRequired ∧
    Lists.read (.logic .allOf) [1,2]
      ⟨some true,.checks [(1,some (legalForm e)),(2,some (investorTypes e))]⟩ =
        .resolved (.test (.condition true)) ∧
    Lists.read (.logic .excludeAny) [4,5]
      ⟨some true,.checks [(4,some e.publiclyTraded),(5,some e.permittedOrRequiredCombinedGroup)]⟩ ≠
        .resolved (.test .excluded) := by
  rw [← all_and_neither]
  simp only [StateOwner.qualifyingEntity,entityEligible,Bool.and_eq_true]
  grind

structure Claimant where
  membership : Holder
  shareTaxable : Int
  guaranteed : Nat
  sameTaxYearAllocationsAndOtherFactsConfirmed : Bool
  deriving FromJson,ToJson,Repr

structure Nominal where
  satisfiesException : Bool
  qualifiedTaxpayer : Bool
  countedNet : Nat
  grossCreditBeforeLimits : Nat
  deriving ToJson,Repr

def investor (c : Claimant) : Except String Nominal :=
  if c.sameTaxYearAllocationsAndOtherFactsConfirmed then
    let q := c.membership
    let n := amountIncluded q c.shareTaxable c.guaranteed
    .ok ⟨exemption q,qualifies q,n,StateOwner.amount n⟩
  else .error "Confirm owner type, all share amounts, election and consent"
end TaxLaw.PteLedger
