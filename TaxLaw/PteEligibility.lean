import TaxLaw.PteClosing
import TaxLaw.ListedRule
namespace TaxLaw.PteLedger
open Lean
open Quoted
open Lists PassThrough

def legalForm (e : EntityElection) :=
  e.kind != .other && (e.kind != .sCorp || e.members.all (fun m =>
    m.guaranteedIncluded == 0 && m.kind != .partnership && m.kind != .corporation))
def investorTypes (e : EntityElection) :=
  !e.members.isEmpty && e.members.all (fun m => m.kind != .disallowed)

theorem all_and_neither (e : EntityElection) : StateOwner.qualifyingEntity e ↔
    read (.logic .allOf) [1,2]
      ⟨some true,.checks [(1,some (legalForm e)),(2,some (investorTypes e))]⟩ =
        .resolved (.test (.condition true)) ∧
    read (.logic .excludeAny) [4,5]
      ⟨some true,.checks [(4,some e.publiclyTraded),(5,some e.permittedOrRequiredCombinedGroup)]⟩ ≠
        .resolved (.test .excluded) := by
  have target : StateOwner.qualifyingEntity e =
      (legalForm e && investorTypes e && !e.publiclyTraded && !e.permittedOrRequiredCombinedGroup) := by
    simp only [StateOwner.qualifyingEntity,entityEligible,legalForm,investorTypes]; grind
  rw [target]
  cases legalForm e <;> cases investorTypes e <;> cases e.publiclyTraded <;>
    cases e.permittedOrRequiredCombinedGroup <;> decide +kernel

inductive Interest where | direct | disregardedLLC | otherDisregarded
  deriving FromJson,ToJson,DecidableEq,Repr
structure Holder where
  form : Interest
  caPersonalTaxpayer17004 : Bool
  partnershipOwner : Bool
  consentForAllTaxableShareAndGuaranteedPayments : Bool
  memberOfElectingEntity : Bool
  deriving FromJson,ToJson,Repr

def named (q : Holder) := q.caPersonalTaxpayer17004 && !q.partnershipOwner &&
  q.consentForAllTaxableShareAndGuaranteedPayments
def entrant (q : Holder) := named q && q.memberOfElectingEntity
def exemption (q : Holder) := q.form == .disregardedLLC && entrant q
def qualifies (q : Holder) := (q.form == .direct && entrant q) || exemption q

def tests (q : Holder) (i : Nat) : List (Nat × Option Bool) :=
  [(i,some (named q)),(i+1,some q.memberOfElectingEntity)]

theorem both_tests (q : Holder) (i : Nat) :
    exemption q ↔ q.form = .disregardedLLC ∧
      read (.logic .allOf) [i,i+1] ⟨some true,.checks (tests q i)⟩ =
        .resolved (.test (.condition true)) := by
  cases k : named q <;> cases g : q.memberOfElectingEntity <;>
    simp [exemption,entrant,tests,Lists.read,select,Operator.arityOk,Values.positions,
      conclusion,combine,supports,k,g]

theorem owner_tests_old (q : Holder) :
    exemption q ↔ q.form = .disregardedLLC ∧
      read (.logic .allOf) [8,9] ⟨some true,.checks (tests q 8)⟩ =
        .resolved (.test (.condition true)) := both_tests q 8

theorem owner_tests_new (q : Holder) :
    exemption q ↔ q.form = .disregardedLLC ∧
      read (.logic .allOf) [9,10] ⟨some true,.checks (tests q 9)⟩ =
        .resolved (.test (.condition true)) := both_tests q 9

def amountIncluded (q : Holder) (distribution : Int) (guaranteed : Nat) :=
  if qualifies q then (distribution+guaranteed).toNat else 0

theorem nonpositive_or_excluded (q : Holder) (income : Int) (fee : Nat) :
    amountIncluded q income fee = 0 ↔
    income+fee ≤ 0 ∨ ¬q.memberOfElectingEntity ∨ ¬named q ∨ q.form = .otherDisregarded := by
  unfold amountIncluded qualifies exemption entrant
  cases q.form <;> simp <;> grind
end TaxLaw.PteLedger
