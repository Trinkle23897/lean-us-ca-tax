import TaxLaw.AttributedFactors
namespace TaxLaw.EnterpriseLaw
open Lean
structure BothAmounts where
  caDollarFraction : Int × Nat
  allDollarFraction : Int × Nat
  triggered : Bool
  deriving Repr,DecidableEq,ToJson
def reported (t : Rat) := (t.num,t.den)
def presenceTest (all : List Row) (k : FactorKind) :=
   BothAmounts.mk (reported (gross all k true)) (reported (gross all k false)) (localPass all k)
def ExactAmount (all : List Row) (k : FactorKind) (v : BothAmounts) :=
   v.caDollarFraction = reported (gross all k true) ∧
   v.allDollarFraction = reported (gross all k false) ∧ (v.triggered ↔ Reached all k)
theorem full_fraction (xs : List Row) (k : FactorKind) (v : BothAmounts) :
    presenceTest xs k = v ↔ ExactAmount xs k v := by
  rw [ExactAmount,←strict_lesser];cases v; simp [presenceTest];grind
structure Nexus where
  organizedInCA : Bool
  commerciallyDomiciledCA : Bool
  activeCAForPecuniaryGain : Bool
  incomePropertyPayrollCompleteAssigned25120Through25137 : Bool
  amounts : List Row
  deriving Repr,ToJson,FromJson
structure FactorOrder where
  sales : BothAmounts
  property : BothAmounts
  compensation : BothAmounts
  doingUnder23101 : Bool
  deriving DecidableEq,Repr,ToJson
def completeRows (n : Nexus) :=
   n.incomePropertyPayrollCompleteAssigned25120Through25137 &&
     decide (n.amounts.map Row.uniqueLot).Nodup && n.amounts.all Row.supported
def createReport (n : Nexus) : FactorOrder :=
   let s := presenceTest n.amounts .sales
   let p := presenceTest n.amounts .property
   let w := presenceTest n.amounts .wages
   ⟨s,p,w,n.organizedInCA || n.commerciallyDomiciledCA || n.activeCAForPecuniaryGain ||
     s.triggered || p.triggered || w.triggered⟩
def business (n : Nexus) := if completeRows n then some (createReport n) else none
def DoesBusiness (n : Nexus) := n.organizedInCA ∨ n.commerciallyDomiciledCA ∨
    n.activeCAForPecuniaryGain ∨ Reached n.amounts .sales ∨ Reached n.amounts .property ∨ Reached n.amounts .wages
def NexusRule (n : Nexus) (r : FactorOrder) :=
    n.incomePropertyPayrollCompleteAssigned25120Through25137 ∧ (n.amounts.map Row.uniqueLot).Nodup ∧
    (∀ y ∈ n.amounts, y.supported) ∧ ExactAmount n.amounts .sales r.sales ∧
    ExactAmount n.amounts .property r.property ∧ ExactAmount n.amounts .wages r.compensation ∧
       (r.doingUnder23101 ↔ DoesBusiness n)
theorem affirmative_contact (n : Nexus) : (createReport n).doingUnder23101 ↔ DoesBusiness n := by
   simp [createReport,DoesBusiness,presenceTest,strict_lesser,or_assoc]
theorem economic_contact (n : Nexus) (r : FactorOrder) : business n = some r ↔ NexusRule n r := by
   unfold NexusRule
   rw [←affirmative_contact,←full_fraction,←full_fraction,←full_fraction]
   have h : completeRows n ↔ n.incomePropertyPayrollCompleteAssigned25120Through25137 ∧
       (n.amounts.map Row.uniqueLot).Nodup ∧ (∀ y ∈ n.amounts, y.supported) := by simp [completeRows,and_assoc]
   unfold business
   cases r; split <;> grind [createReport]
end TaxLaw.EnterpriseLaw
