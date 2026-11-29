import TaxLaw.EmployerOptionReporting
namespace TaxLaw.MinimumLaw
open Lean
open EmployeeStock (parentChain newGrant substituted modifiedPrice)

inductive Connection where
  | ordinaryGrant | assumptionOrSubstitution | continuousEmployment
  deriving DecidableEq, Repr, ToJson, FromJson
inductive AnchorCompany where
  | employer | grantor | issuingOrAssuming
  deriving DecidableEq, Repr, ToJson, FromJson

structure Chain where
  purpose : Connection
  endpoint : AnchorCompany
  grantTimeExceptTransactionTimeForAssumption : Bool
  unbrokenInParentOrSubsidiaryDirection : Bool
  votingBP : List Nat
  deriving Repr, ToJson, FromJson

def linked (x : Chain) :=
  x.grantTimeExceptTransactionTimeForAssumption && x.unbrokenInParentOrSubsidiaryDirection &&
  ((x.purpose == .continuousEmployment) == (x.endpoint != .employer)) && parentChain x.votingBP

theorem each_link_required (x : Chain) (v : Bool) :
    some (linked x) = some v ↔ (v = true ↔ x.grantTimeExceptTransactionTimeForAssumption ∧
      x.unbrokenInParentOrSubsidiaryDirection ∧
      (x.purpose = .continuousEmployment ↔ x.endpoint ≠ .employer) ∧
      x.votingBP ≠ [] ∧ ∀ n ∈ x.votingBP, 5000 ≤ n ∧ n ≤ 10000) := by
  rw [Option.some.injEq, Bool.eq_iff_iff]
  have anchor : (x.purpose == .continuousEmployment) = (x.endpoint != .employer) ↔
      (x.purpose = .continuousEmployment ↔ x.endpoint ≠ .employer) := by
    rw [Bool.eq_iff_iff]
    simp
  simp [linked,parentChain,anchor,iff_comm,and_assoc]

structure Package where
  number : Nat
  strike : Nat
  fmv : Nat
  deriving Repr, ToJson, FromJson

structure Substitution where
  replaced : Package
  newOption : Package
  byEligibleCorporationBecauseOfCorporateTransaction : Bool
  oldRightsSubstitutedOrAssumedWithoutOverlap : Bool
  retainsAllTermsStillOperative : Bool
  additionalBenefits : Bool
  deriving Repr, ToJson, FromJson

/-- Homogeneous terms per share in both packages, tested immediately
    before and after the transaction. Restrict to nonnegative spreads. -/
def comparable (p : Package) := p.number > 0 && p.fmv > 0 && p.fmv ≥ p.strike
def difference (p : Package) : Int := (p.number*p.fmv:Int) - p.number*p.strike

def legalSubstitution (s : Substitution) : Option Bool :=
  let o := s.replaced
  let n := s.newOption
  if !(comparable o && comparable n) then none else
  some (substituted s.byEligibleCorporationBecauseOfCorporateTransaction s.additionalBenefits
        (o.number*o.fmv) (o.number*o.strike) (n.number*n.fmv) (n.number*n.strike) &&
        s.oldRightsSubstitutedOrAssumedWithoutOverlap && s.retainsAllTermsStillOperative &&
        o.strike*n.fmv ≤ n.strike*o.fmv)

theorem aggregate_and_per_share (s : Substitution) (v : Bool) :
    legalSubstitution s = some v ↔ comparable s.replaced ∧ comparable s.newOption ∧
    (v = true ↔ s.byEligibleCorporationBecauseOfCorporateTransaction ∧
       s.oldRightsSubstitutedOrAssumedWithoutOverlap ∧ s.retainsAllTermsStillOperative ∧
       ¬s.additionalBenefits ∧ difference s.newOption ≤ difference s.replaced ∧
       s.replaced.strike*s.newOption.fmv ≤ s.newOption.strike*s.replaced.fmv) := by
  cases v <;> simp [legalSubstitution, substituted, difference] <;> grind

structure Change where
  extendedOrRenewed : Bool
  givesAdditionalBenefits : Bool
  solelyUnder424a : Bool
  solelyToSatisfy423b9 : Bool
  solelyAcceleratesPartNotImmediatelyExercisable : Bool
  deriving Repr, ToJson, FromJson

def restart (x : Change) :=
  newGrant x.extendedOrRenewed x.givesAdditionalBenefits x.solelyUnder424a
           x.solelyToSatisfy423b9 x.solelyAcceleratesPartNotImmediatelyExercisable

theorem modification_or_renewal (x : Change) (v : Bool) :
    some (restart x) = some v ↔ (v = true ↔ x.extendedOrRenewed ∨
      (x.givesAdditionalBenefits ∧ ¬(x.solelyUnder424a ∨ x.solelyToSatisfy423b9 ∨
                                      x.solelyAcceleratesPartNotImmediatelyExercisable))) := by
  cases v <;> simp [restart,newGrant] <;> grind

def purchaseHigh (q : Nat × List Nat) := modifiedPrice q.1 q.2
theorem through_all_changes (q : Nat × List Nat) (v : Nat) :
    some (purchaseHigh q) = some v ↔ v ∈ q.1 :: q.2 ∧ ∀ k ∈ q.1 :: q.2, k ≤ v := by
  have bound (start : Nat) (xs : List Nat) :
      let result := xs.foldl max start
      result ∈ start :: xs ∧ ∀ k ∈ start :: xs, k ≤ result := by
    induction xs generalizing start with
    | nil => simp
    | cons a xs ih =>
      have h := ih (max start a)
      clear ih
      simp only [List.foldl_cons,List.mem_cons] at h ⊢
      obtain ⟨member, all⟩ := h
      have top := all _ (.inl rfl)
      refine ⟨?_,?_⟩
      · rcases member with eq | mem
        · rw [eq]; omega
        · exact .inr (.inr mem)
      · intro k hk
        rcases hk with rfl | rfl | mem
        · omega
        · omega
        · exact all k (.inr mem)
  have h := bound q.1 q.2
  simp only [purchaseHigh,modifiedPrice,Option.some.injEq]
  constructor
  · rintro rfl; exact h
  · intro hv
    exact Nat.le_antisymm (hv.2 _ h.1) (h.2 _ hv.1)

def changedStrike (k : Nat) : Substitution :=
  ⟨⟨100,20,40⟩,⟨30,k,80⟩,true,true,true,false⟩
end TaxLaw.MinimumLaw
