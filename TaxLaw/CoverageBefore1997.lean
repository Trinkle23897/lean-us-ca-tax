import TaxLaw.OnlyQualifiedProtection
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
structure Existing where
  issued : Date
  metSitusStateLawAtIssue : Bool
  insuredUnderStatutoryStatePlanOnDec31 : Bool
  contractIdentityRetained : Bool
  deriving Repr,ToJson,FromJson
def legacy (x : Existing) : Option (Bool × Bool) :=
 if !x.issued.valid then none else
   let deemed := x.contractIdentityRetained &&
     (x.issued.year≤1996 && x.metSitusStateLawAtIssue || x.insuredUnderStatutoryStatePlanOnDec31)
   some (deemed,deemed)
theorem contract_and_care_deemed (x : Existing) (v : Bool × Bool) :
 legacy x=some v ↔ x.issued.valid ∧ v.1=v.2 ∧ (v.1=true ↔ x.contractIdentityRetained ∧
   ((x.issued.year<1997 ∧ x.metSitusStateLawAtIssue) ∨ x.insuredUnderStatutoryStatePlanOnDec31)) := by
 cases v; simp [legacy];grind
structure DifferentPayments where
  dailyIssued : Date
  reimbursingIssued : Date
  eitherExchangedOrModifiedToIncreaseCoveredAmountsAfterCutoff : Bool
  reimbursement : Nat
  deriving Repr,ToJson,FromJson
def reimbursementInFormula (x : DifferentPayments) : Option Nat :=
 if x.dailyIssued.valid && x.reimbursingIssued.valid then
  if max x.dailyIssued.stamp x.reimbursingIssued.stamp≤19960731 &&
       !x.eitherExchangedOrModifiedToIncreaseCoveredAmountsAfterCutoff then some 0
  else some x.reimbursement
 else none
theorem separately_grandfathered (p : DifferentPayments) (v : Nat) :
 reimbursementInFormula p=some v ↔ p.dailyIssued.valid ∧ p.reimbursingIssued.valid ∧
    v=(if p.dailyIssued.stamp≤19960731 ∧ p.reimbursingIssued.stamp≤19960731 ∧
      ¬p.eitherExchangedOrModifiedToIncreaseCoveredAmountsAfterCutoff then 0 else p.reimbursement) := by
 unfold reimbursementInFormula;grind
end TaxLaw.DefinitionLaw
