import TaxLaw.ElectingComponents
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Legacy LegacyTransition EdgeState)
deriving instance Repr,ToJson,FromJson for Legacy, LegacyTransition

structure OldContract where
   terms : Legacy
   taxpayerLaterCoveredOrDeficiencyNoticed : Bool
   initialMonth : Nat
   stillRequiredFirst2003Year : Bool
   boardGrantChanges : Bool
   avoidanceOrReflectionNeedsConditions : Bool
   deriving Repr,ToJson,FromJson

structure ContractTerm where
   afterAnniversaryMonths : Nat
   mayEndEarly : Bool
   requireConditionsCanIncludeChangeYearIncome : Bool
   converted : Option EdgeState
   deriving Repr,ToJson,DecidableEq

def contractLength (x : Legacy) :=
    84+12*x.priorAnnualRenewals+
       if x.noticeDaysBeforeCurrentRenewal.any (·≥90) then 0 else 12

def rolloverContract (x : OldContract) : Option ContractTerm :=
    let t := x.terms
    if 1988≤t.startYear && t.startYear<2003 &&
        (t.originalContractAllTaxable || x.taxpayerLaterCoveredOrDeficiencyNoticed) then
      some ⟨contractLength t,t.permission || t.largerNonelectingAcquirerMeasuredByEquity,
        x.boardGrantChanges && x.avoidanceOrReflectionNeedsConditions,
        if x.stillRequiredFirst2003Year then some (.current x.initialMonth) else none⟩
    else none

theorem rollover_preserves_date (x : OldContract) (v : ContractTerm) :
   rolloverContract x=some v ↔ 1988≤x.terms.startYear ∧ x.terms.startYear<2003 ∧
    (x.terms.originalContractAllTaxable ∨ x.taxpayerLaterCoveredOrDeficiencyNoticed) ∧
    ((∃ d,x.terms.noticeDaysBeforeCurrentRenewal=some d ∧ 90≤d ∧
       v.afterAnniversaryMonths=84+12*x.terms.priorAnnualRenewals) ∨
     ((∀ d,x.terms.noticeDaysBeforeCurrentRenewal=some d → d<90) ∧
       v.afterAnniversaryMonths=96+12*x.terms.priorAnnualRenewals)) ∧
    (v.mayEndEarly ↔ x.terms.permission ∨ x.terms.largerNonelectingAcquirerMeasuredByEquity) ∧
    (v.requireConditionsCanIncludeChangeYearIncome ↔
       x.boardGrantChanges ∧ x.avoidanceOrReflectionNeedsConditions) ∧
    v.converted=(if x.stillRequiredFirst2003Year then some (.current x.initialMonth) else none) := by
   rcases v with ⟨m,a,b,d⟩
   simp [rolloverContract];rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b)]
   cases k : x.terms.noticeDaysBeforeCurrentRenewal <;> simp [contractLength,k,and_assoc] <;> grind

/-- Dates are resolved first days after the relevant taxable years,
    including any fiscal-year period straddling January 1, 1994. -/
def endOldContract (x : LegacyTransition) : Option Nat :=
   if !x.contractInEffectDecember1993 then none else
   some (if x.groupMixedTaxYears && !x.applying25115
         then max x.firstDayFirstTaxYearBeginningIn1994 x.firstDayAllMembersFinishedSpanningYear
         else x.firstDayFirstTaxYearBeginningIn1994)

theorem last_member_except_for_fee (x : LegacyTransition) (v : Option Nat) :
    some (endOldContract x)=some v ↔
      (¬x.contractInEffectDecember1993 ∧ v=none) ∨
      (x.contractInEffectDecember1993 ∧
       ((x.groupMixedTaxYears ∧ ¬x.applying25115 ∧
         v=some (max x.firstDayFirstTaxYearBeginningIn1994 x.firstDayAllMembersFinishedSpanningYear)) ∨
        ((x.applying25115 ∨ ¬x.groupMixedTaxYears) ∧ v=some x.firstDayFirstTaxYearBeginningIn1994))) := by
  simp [endOldContract];grind

def renewedContract (days : Nat) : OldContract :=
    ⟨⟨1999,true,2,some days,false,false⟩,false,1,true,false,false⟩
end TaxLaw.CompanyGroupLaw
