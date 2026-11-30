import TaxLaw.ConsolidatedIncomeRestrictions
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)

/-- Intragroup stock and substituted-basis property, for dispositions
    and excess loss accounts only. E&P before §1503(e)(1)(B) includes
    the otherwise excluded cancellation income. -/
structure ShareAccount where
  sameGroupPastOrPresentDifferentMembers : Bool
  stockOrSubstitutedBasis : Bool
  yearsOfConsolidation : Bool
  dispositionOrExcessLoss : Bool
  reconstructedWithout312kAndNExcept7 : Int
  incomeExcluded108 : Nat
  appliedAgainstNonBasisAttributes : Nat
  preConsolidationAnd50cBasisCorrection : Int
  proposedExcessLossReductionForDebtBasis : Nat
  deriving Repr,ToJson,FromJson

def accountAdjustment (x : ShareAccount) : Option (Option Int × Nat) :=
  if x.appliedAgainstNonBasisAttributes>x.incomeExcluded108 then none else
  let live := x.sameGroupPastOrPresentDifferentMembers && x.stockOrSubstitutedBasis &&
     x.yearsOfConsolidation && x.dispositionOrExcessLoss
  let offset := x.incomeExcluded108-x.appliedAgainstNonBasisAttributes
  let ep := x.reconstructedWithout312kAndNExcept7-offset+x.preConsolidationAnd50cBasisCorrection
  some (if live then some ep else none, x.proposedExcessLossReductionForDebtBasis)

theorem stock_and_substituted_basis (x : ShareAccount) (v : Option Int × Nat) :
    accountAdjustment x=some v ↔
     x.appliedAgainstNonBasisAttributes≤x.incomeExcluded108 ∧
     v.2=x.proposedExcessLossReductionForDebtBasis ∧
     v.1=(if x.sameGroupPastOrPresentDifferentMembers ∧ x.stockOrSubstitutedBasis ∧
       x.yearsOfConsolidation ∧ x.dispositionOrExcessLoss
       then some (x.reconstructedWithout312kAndNExcept7+x.preConsolidationAnd50cBasisCorrection+
         x.appliedAgainstNonBasisAttributes-x.incomeExcluded108) else none) := by
  obtain ⟨a,b⟩ := v
  simp [accountAdjustment,and_assoc];grind

structure GroupProcedure where
   requiredOrFiled : Bool
   lastLegalDay : Date
   prescribed1502 : Date
   deriving Repr,ToJson,FromJson

def lawForGroup (x : GroupProcedure) : Option Bool :=
  if x.lastLegalDay.valid && x.prescribed1502.valid then
     some (x.requiredOrFiled && x.prescribed1502.stamp<x.lastLegalDay.stamp) else none

theorem prescribed_before_filing_deadline (x : GroupProcedure) (v : Bool) :
  lawForGroup x=some v ↔ x.lastLegalDay.valid ∧ x.prescribed1502.valid ∧
    (v ↔ x.requiredOrFiled ∧ x.prescribed1502.stamp<x.lastLegalDay.stamp) := by
  simp [lawForGroup,and_assoc];rw [Bool.eq_iff_iff (b:=v)];simp [iff_comm]
end TaxLaw.CompanyGroupLaw
