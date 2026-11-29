import TaxLaw.PrepaidFarms
namespace TaxLaw.CarryLaw
open Lean
-- RTC §17551. This selector reports which text applies under
-- this section. A specific contrary provision has priority.
inductive AccountingRule where
 | deposit444c1 | time451b (specifiedCardFee : Bool) | energy451k | deferral457 | deferral457A | otherE
 deriving Repr,ToJson,FromJson,DecidableEq
inductive TextChoice where
 | specifiedDate | currentFederal | disapplied | separateStateRule
 deriving Repr,ToJson,DecidableEq
def specificExclusion : AccountingRule → Bool
 | .time451b k=>k
 | .deposit444c1|.energy451k|.deferral457A=>true
 | _=>false
def applyingE (x : AccountingRule × Bool) : TextChoice :=
 if x.2 then .separateStateRule
 else if specificExclusion x.1 then .disapplied
 else if x.1=.deferral457 then .currentFederal else .specifiedDate
def Omitted (r : AccountingRule) :=
 r=.deposit444c1 ∨ r=.time451b true ∨ r=.energy451k ∨ r=.deferral457A
theorem subchapter_exceptions (x : AccountingRule × Bool) (a : TextChoice) :
 some (applyingE x)=some a ↔ (x.2 ∧ a=.separateStateRule) ∨
 (¬x.2 ∧ ((Omitted x.1 ∧ a=.disapplied) ∨ (x.1=.deferral457 ∧ a=.currentFederal) ∨
            (¬Omitted x.1 ∧ x.1≠.deferral457 ∧ a=.specifiedDate))) := by
 cases k:x.1 <;>simp [applyingE,Omitted,specificExclusion,k] <;>grind
structure PlanAmounts where
 deductionYear : Nat
 exclusion457Otherwise : Nat
 maximumUnder20100101Including414v : Nat
 amountNotExcludedUnderA : Nat
 conformsInBothAndNotDistributed : Bool
 deriving Repr,ToJson,FromJson
def deferredBasis (x : PlanAmounts) :=
 let allowed:= if x.deductionYear<2025 then min x.exclusion457Otherwise x.maximumUnder20100101Including414v
               else x.exclusion457Otherwise
 (allowed,if x.deductionYear<2002 then 0 else x.amountNotExcludedUnderA,
      decide (2002≤x.deductionYear) && x.conformsInBothAndNotDistributed)
theorem recover_under17085 (x : PlanAmounts) (v : Nat × Nat × Bool) :
 some (deferredBasis x)=some v ↔
 (x.deductionYear≥2025 → v.1=x.exclusion457Otherwise) ∧
 (x.deductionYear<2025 → v.1=min x.exclusion457Otherwise x.maximumUnder20100101Including414v) ∧
 (x.deductionYear≥2002 → v.2.1=x.amountNotExcludedUnderA) ∧
 (x.deductionYear<2002 → v.2.1=0) ∧
 (v.2.2 ↔ x.deductionYear≥2002 ∧ x.conformsInBothAndNotDistributed) := by
 obtain ⟨i,j,b⟩:=v; simp [deferredBasis];grind
-- §17560 installment payments. §453(l)(3)(B) and §453A(c)(2)
-- interest amounts must be independently determined, substituting
-- the §17041 maximum for the latter. Avoid stacking both streams
-- on one instrument without an independent liability determination.
structure DeferredCharge where
 qualifying453l2BPaymentReceivedThisYear : Bool
 qualifying453AOutstandingAtClose : Bool
 amount453l3B : Nat
 amount453Ac2At17041Max : Nat
 deriving Repr,ToJson,FromJson
def twoIncreases (x : DeferredCharge) :=
 (if x.qualifying453l2BPaymentReceivedThisYear then x.amount453l3B else 0,
  if x.qualifying453AOutstandingAtClose then x.amount453Ac2At17041Max else 0)
theorem addition_to_personal_tax (x : DeferredCharge) (v : Nat × Nat) :
 some (twoIncreases x)=some v ↔
 (x.qualifying453l2BPaymentReceivedThisYear → v.1=x.amount453l3B) ∧
 (¬x.qualifying453l2BPaymentReceivedThisYear → v.1=0) ∧
 (x.qualifying453AOutstandingAtClose → v.2=x.amount453Ac2At17041Max) ∧
 (¬x.qualifying453AOutstandingAtClose → v.2=0) := by
 cases v; unfold twoIncreases;grind
structure ActChanges where
 firstYear : Nat
 secondYear : Nat
 year : Nat
 adjustment481 : Int
 deriving Repr,ToJson,FromJson
-- Express the required §481 adjustment in half-dollars.
def installmentRules (x : ActChanges) :=
 if x.firstYear<1990 || x.secondYear≤x.firstYear then none else
 some (true,decide (1987≤x.year),decide (1990≤x.year),
       (if x.year=x.firstYear then x.adjustment481 else 0)+
       (if x.year=x.secondYear then x.adjustment481 else 0))
theorem split1990 (x : ActChanges) (v : Bool × Bool × Bool × Int) :
 installmentRules x=some v ↔ 1990≤x.firstYear ∧ x.firstYear<x.secondYear ∧ v.1 ∧
 (v.2.1 ↔ 1987≤x.year) ∧ (v.2.2.1 ↔ 1990≤x.year) ∧
 v.2.2.2=(if x.year=x.firstYear then x.adjustment481 else 0)+
         (if x.year=x.secondYear then x.adjustment481 else 0) := by
 obtain ⟨a,b,c,d⟩:=v; unfold installmentRules;grind
end TaxLaw.CarryLaw
