import TaxLaw.CheckCorporateFederal
import TaxLaw.CheckCorporateAssessment

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

inductive SavingsKind where
  | mutual | otherBank (hasShares subjectToMutualBankLaw operatesUnderThatLaw : Bool)
  | cooperativeBank | domesticBuildingLoan | savingsAssociation (chartered supervised : Bool)
  | other
  deriving Repr, ToJson, FromJson

def includedMutual : SavingsKind → Bool
  | .mutual => true
  | .otherBank shares subject operates => shares && subject && operates
  | _ => false

def eligible591 : SavingsKind → Bool
  | .cooperativeBank | .domesticBuildingLoan => true
  | .savingsAssociation chartered supervised => chartered && supervised
  | k => includedMutual k

inductive PaymentPurpose where
  | depositInterest | depositDividend | withdrawableAccountInterest | withdrawableAccountDividend | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure DepositPayment where
  purpose : PaymentPurpose
  paidOrCreditedToHolder : Bool
  onDemandSubjectOnlyToCustomaryNotice : Bool
  cents : Nat
  deriving Repr, ToJson, FromJson

def payable591 (q : DepositPayment) : Bool :=
  q.paidOrCreditedToHolder && q.onDemandSubjectOnlyToCustomaryNotice && q.purpose != .other

def DepositCredits : List DepositPayment → Nat → Prop
  | [], n => n = 0
  | p :: more, n =>
    let admitted := p.purpose ≠ .other ∧ p.onDemandSubjectOnlyToCustomaryNotice ∧ p.paidOrCreditedToHolder
    (admitted ∧ ∃ m, n = m + p.cents ∧ DepositCredits more m) ∨
    (¬admitted ∧ DepositCredits more n)

def depositCents (ps : List DepositPayment) :=
  ((ps.filter payable591).map (·.cents)).sum

theorem applied_to_each_deposit (ps : List DepositPayment) (n : Nat) :
    depositCents ps = n ↔ DepositCredits ps n := by
  induction ps generalizing n with
  | nil => simp [depositCents, DepositCredits, eq_comm]
  | cons p ps ih =>
    have h : payable591 p ↔ p.purpose ≠ .other ∧ p.onDemandSubjectOnlyToCustomaryNotice ∧
        p.paidOrCreditedToHolder := by simp [payable591]; grind
    simp only [DepositCredits, ← h, ← ih, depositCents]
    by_cases ok : payable591 p <;> simp [ok, Nat.add_comm, eq_comm]

structure BankCredits where
  institution : SavingsKind
  disjointEntries : List DepositPayment
  deriving Repr, ToJson, FromJson

structure DepositorDeduction where
  mutualForPartII : Bool
  deductibleCents : Nat
  deriving Repr, ToJson, DecidableEq

def run591 (b : BankCredits) : Outcome DepositorDeduction :=
  assess (eligible591 b.institution) false ⟨includedMutual b.institution, depositCents b.disjointEntries⟩

def Law591 (b : BankCredits) (y : Outcome DepositorDeduction) : Prop :=
  let k := b.institution
  let statutoryBank := k = .mutual ∨ k = .otherBank true true true
  Determination (statutoryBank ∨ k = .cooperativeBank ∨ k = .domesticBuildingLoan ∨
    k = .savingsAssociation true true) False
    (fun d => (d.mutualForPartII ↔ statutoryBank) ∧ DepositCredits b.disjointEntries d.deductibleCents) y

theorem savings_deduction (b : BankCredits) (y : Outcome DepositorDeduction) :
    run591 b = y ↔ Law591 b y := by
  unfold run591 Law591
  apply determines
  · cases b.institution <;> simp [eligible591, includedMutual, and_assoc]
  · simp
  · intro d
    cases d
    simp only [DepositorDeduction.mk.injEq, applied_to_each_deposit]
    cases b.institution <;> simp [includedMutual] <;> grind

def section591 : Rule := rule Law591 run591 savings_deduction
  ⟨.otherBank true true true,[⟨.depositInterest,true,true,1200⟩,⟨.depositDividend,true,false,800⟩]⟩

/-- After the §594 allocation, each department has its own taxable income.
    The regular taxes under §§11(b) and 801 are computed before credits. -/
structure MutualPartial where
  bank : MutualBank
  nonLifeTaxableCentsExcludingDepartment : Option Int
  lifeTaxableCentsOnlyDepartment : Option Int
  deriving Repr, ToJson, FromJson

def partialsNeeded := "Taxable income for each business after allocation, cents"

structure SplitIncomeTaxes where
  ordinaryHundredthsOfCent : Nat
  lifeHundredthsOfCent : Nat
  totalHundredthsOfCent : Nat
  deriving Repr, ToJson, DecidableEq

def run594 (x : MutualPartial) : Outcome SplitIncomeTaxes :=
  if !splitBank x.bank then .outside else
    match x.nonLifeTaxableCentsExcludingDepartment, x.lifeTaxableCentsOnlyDepartment with
    | some ordinary, some life =>
      let a := federalAmount ordinary
      let b := federalAmount life
      .special ⟨a,b,a+b⟩
    | _, _ => .needs partialsNeeded

def Law594 (x : MutualPartial) (y : Outcome SplitIncomeTaxes) : Prop :=
  (¬Department x.bank ∧ y = .outside) ∨
  (Department x.bank ∧
    (((x.nonLifeTaxableCentsExcludingDepartment = none ∨ x.lifeTaxableCentsOnlyDepartment = none) ∧ y = .needs partialsNeeded) ∨
     ∃ a b s t, x.nonLifeTaxableCentsExcludingDepartment = some a ∧ x.lifeTaxableCentsOnlyDepartment = some b ∧
       Amount11 a s ∧ Amount11 b t ∧ y = .special ⟨s,t,t+s⟩))

theorem sum_in_lieu (x : MutualPartial) (y : Outcome SplitIncomeTaxes) : run594 x = y ↔ Law594 x y := by
  unfold run594 Law594
  rw [← separate_department]
  cases splitBank x.bank <;> cases x.nonLifeTaxableCentsExcludingDepartment <;>
    cases x.lifeTaxableCentsOnlyDepartment <;> simp [← twenty_one, Nat.add_comm, eq_comm]

def mutualExample : MutualPartial := ⟨⟨true,false,true,true,true,true⟩,some 1400,some 500⟩
def section594 : Rule := rule Law594 run594 sum_in_lieu mutualExample

theorem shares_expand_only_the_general_definition :
    let shares := {mutualExample.bank with stockRepresentedByShares := true}
    run591 ⟨.otherBank true true true,[⟨.depositInterest,true,true,1200⟩]⟩ = .ordinary ⟨true,1200⟩ ∧
    run594 {mutualExample with bank := shares} = .outside ∧
    run594 mutualExample = .special ⟨29400,10500,39900⟩ ∧
    run594 {mutualExample with lifeTaxableCentsOnlyDepartment := some (-500)} = .special ⟨29400,0,29400⟩ ∧
    run11 {ordinaryYear with savings := some mutualExample.bank} = .special (.under594 false) :=
  by decide +kernel
end TaxLaw.CheckCorporate
