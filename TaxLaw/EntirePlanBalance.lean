import TaxLaw.DeferredWagesOnBothForms
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)

/-- IRC §402(e)(4)(D)(ii). Group trusts within the plan and plans of
    the same employer and kind. Each entry describes one source of
    the employee's credit before the three statutory exclusions.
    Values payable to multiple trusts are aggregated by the caller. -/
inductive PlanKind where
  | pension | profitSharing | stockBonus
  deriving Repr, DecidableEq, ToJson, FromJson

structure CreditSource where
  employer : Nat
  category : PlanKind
  qualified401aTrustOrAnnuity404a2 : Bool
  grossCredit : Nat
  accumulatedDeductibleEmployee : Nat
  payableToAlternateUnderQDRO : Nat
  fromDefinedContributionToQualifiedCOLA : Nat
  deriving Repr, ToJson, FromJson

def excludedBalance (a : CreditSource) :=
  a.accumulatedDeductibleEmployee + a.payableToAlternateUnderQDRO +
    a.fromDefinedContributionToQualifiedCOLA

structure PlanGroup where
  employer : Nat
  category : PlanKind
  trustsAndContracts : List CreditSource
  completeListExclusionsReviewedDisjoint : Bool
  deriving Repr, ToJson, FromJson

def inGroup (p : PlanGroup) (a : CreditSource) :=
  a.employer == p.employer && a.category == p.category && a.qualified401aTrustOrAnnuity404a2

def trusts (p : PlanGroup) := p.trustsAndContracts.filter (inGroup p)

theorem combine_same_kind (p : PlanGroup) (a : CreditSource) :
    a ∈ trusts p ↔ a ∈ p.trustsAndContracts ∧ a.employer = p.employer ∧
    a.category = p.category ∧ a.qualified401aTrustOrAnnuity404a2 := by
  simp [trusts,inGroup,and_assoc]

def planBalance (p : PlanGroup) : Option Nat :=
  let l := trusts p
  if p.completeListExclusionsReviewedDisjoint && !l.isEmpty &&
     l.all (fun a => excludedBalance a ≤ a.grossCredit)
  then some ((l.map (fun a => a.grossCredit - excludedBalance a)).sum)
  else none

private theorem reconcileSources (l : List CreditSource)
    (h : ∀ a ∈ l, excludedBalance a ≤ a.grossCredit) :
    (l.map (fun a => a.grossCredit - excludedBalance a)).sum +
      (l.map excludedBalance).sum = (l.map CreditSource.grossCredit).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons]
    have bound := h a (by simp)
    have h' := ih (by intros; apply h; simp_all)
    omega

def Entire (p : PlanGroup) (balance : Nat) :=
  p.completeListExclusionsReviewedDisjoint ∧ trusts p ≠ [] ∧
  (∀ a ∈ trusts p, excludedBalance a ≤ a.grossCredit) ∧
  balance + ((trusts p).map excludedBalance).sum = ((trusts p).map CreditSource.grossCredit).sum

theorem entire_balance (p : PlanGroup) (n : Nat) : planBalance p = some n ↔ Entire p n := by
  simp [Entire,planBalance]
  grind [reconcileSources]

/-- These are facts about when the balance becomes payable. The
    employee's dates govern even if the payee is younger. -/
structure BecamePayable where
  birth : Date
  payable : Date
  onDeath : Bool
  becauseOfSeparation : Bool
  disabled72m7 : Bool
  employeeWithout401c1 : Bool
  selfEmployed401c1 : Bool
  deriving Repr, ToJson, FromJson

def causeOfPayment (p : BecamePayable) : Option Bool :=
  let half := ISO.afterMonths p.birth 714
  if !p.birth.valid || !p.payable.valid || !half.valid || p.payable.stamp < p.birth.stamp then none
  else some (p.onDeath || p.payable.stamp ≥ half.stamp ||
    (p.employeeWithout401c1 && p.becauseOfSeparation) || (p.selfEmployed401c1 && p.disabled72m7))

def HasCause (p : BecamePayable) (v : Bool) :=
  p.birth.valid ∧ p.payable.valid ∧ (ISO.afterMonths p.birth 714).valid ∧
  p.birth.stamp ≤ p.payable.stamp ∧ (v ↔ p.onDeath ∨
    (ISO.afterMonths p.birth 714).stamp ≤ p.payable.stamp ∨
    (p.becauseOfSeparation ∧ p.employeeWithout401c1) ∨
    (p.disabled72m7 ∧ p.selfEmployed401c1))

theorem four_triggers (p : BecamePayable) (v : Bool) :
    causeOfPayment p = some v ↔ HasCause p v := by
  unfold HasCause causeOfPayment
  cases v <;> simp <;> grind

def samePensions : PlanGroup :=
  ⟨1,.pension,[⟨1,.pension,true,62000,1000,11000,0⟩,⟨1,.pension,true,30000,0,0,0⟩,
    ⟨1,.profitSharing,true,44000,0,0,0⟩,⟨2,.pension,true,1000,0,0,0⟩],true⟩
def oldEmployee (day : Nat) : BecamePayable :=
  ⟨⟨1936,1,day⟩,⟨2025,5,21⟩,true,false,false,true,false⟩
end TaxLaw.RetirementLaw
