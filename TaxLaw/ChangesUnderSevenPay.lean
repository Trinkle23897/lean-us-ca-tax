import TaxLaw.ChangesInProtection
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
structure Modification where
 contractYear : Nat
 benefitsReduced : Bool
 dueToNonpayment : Bool
 elapsedDaysToReinstatement : Option Nat
 payoutRequiresOtherInsuredDeath : Bool
 nowBelowLowestFirstSevenYears : Bool
 changedItemNotPreviouslyReflected : Bool
 increasedDeathOrAddedOrIncreasedQualifiedBenefit : Bool
 increaseSolelyRequiredMinimumPremiumOrTheirEarnings : Bool
 regulatoryIndexedRatableCOLA : Bool
 otherMaterialChange : Bool
 onlyProtectedQualifiedLTCRiderChange : Bool
 deriving Repr,ToJson,FromJson
structure Renew where
 rerunAtLowerLevelFromIssue : Bool
 restartAtChangeAdjustingForSurrenderValue : Bool
 deriving Repr,DecidableEq,ToJson
def rerate (m : Modification) : Option Renew :=
 if m.contractYear=0 then none else
 let lowered := Conform.recomputeMEC m.contractYear m.benefitsReduced
                     m.dueToNonpayment m.elapsedDaysToReinstatement
 let secondDeath := m.benefitsReduced && m.payoutRequiresOtherInsuredDeath && m.nowBelowLowestFirstSevenYears
 let growing := Conform.restartMEC true m.increasedDeathOrAddedOrIncreasedQualifiedBenefit
               m.increaseSolelyRequiredMinimumPremiumOrTheirEarnings m.regulatoryIndexedRatableCOLA
 let reset := m.changedItemNotPreviouslyReflected && (growing || m.otherMaterialChange) &&
               !m.onlyProtectedQualifiedLTCRiderChange
 some ⟨lowered || secondDeath,reset⟩
def NoRepaymentPause (m : Modification) :=
   ¬(m.dueToNonpayment ∧ ∃ t≤90,m.elapsedDaysToReinstatement=some t)
theorem reductions_differ (m : Modification) (v : Renew) :
 rerate m=some v ↔ m.contractYear>0 ∧
   (v.rerunAtLowerLevelFromIssue=true ↔ m.benefitsReduced ∧
     ((m.contractYear≤7 ∧ NoRepaymentPause m) ∨ m.payoutRequiresOtherInsuredDeath ∧ m.nowBelowLowestFirstSevenYears)) ∧
   (v.restartAtChangeAdjustingForSurrenderValue=true ↔ ¬m.onlyProtectedQualifiedLTCRiderChange ∧
     m.changedItemNotPreviouslyReflected ∧
       (m.otherMaterialChange ∨ (m.increasedDeathOrAddedOrIncreasedQualifiedBenefit ∧
        ¬m.increaseSolelyRequiredMinimumPremiumOrTheirEarnings ∧ ¬m.regulatoryIndexedRatableCOLA))) := by
 have c : m.elapsedDaysToReinstatement.any (fun x => decide (x≤90))=true ↔
             ∃ t≤90,m.elapsedDaysToReinstatement=some t := by cases m.elapsedDaysToReinstatement <;>simp
 unfold NoRepaymentPause
 rw [←c]
 cases v
 simp only [rerate,Conform.recomputeMEC,Conform.restartMEC]
 split
 · simp_all
 · simp only [Option.some.injEq,Renew.mk.injEq]; rw [Bool.eq_iff_iff,Bool.eq_iff_iff];simp;grind

structure SmallPolicy where
 initialIncludingPreviousBySameCompanyToSameHolder : Nat
 nondecreasingAnnualPaymentsRequired : Nat
 otherwiseSevenLevelAnnual : Nat
 deriving Repr,ToJson,FromJson
def adjustmentSeven (q : SmallPolicy) :=
 q.otherwiseSevenLevelAnnual+(if q.initialIncludingPreviousBySameCompanyToSameHolder≤10000 ∧
                7≤q.nondecreasingAnnualPaymentsRequired then 75 else 0)
theorem small_contract_each_premium (p : SmallPolicy) (v : Nat) :
 some (adjustmentSeven p)=some v ↔
   (p.initialIncludingPreviousBySameCompanyToSameHolder≤10000 ∧ p.nondecreasingAnnualPaymentsRequired≥7 ∧
     v=p.otherwiseSevenLevelAnnual+75) ∨
   ((p.initialIncludingPreviousBySameCompanyToSameHolder>10000 ∨ p.nondecreasingAnnualPaymentsRequired<7) ∧
     v=p.otherwiseSevenLevelAnnual) := by unfold adjustmentSeven;grind
def reinstated (d : Nat) : Modification :=
  ⟨7,true,true,some d,false,false,false,false,false,false,false,false⟩
end TaxLaw.DefinitionLaw
