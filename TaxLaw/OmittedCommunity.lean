import TaxLaw.SpousesApart
namespace TaxLaw.ReceiptsLaw
open Lean
open OrdinaryBase Returns
deriving instance Repr,ToJson,FromJson for Separate
deriving instance Repr,ToJson,DecidableEq for Allocation
structure Omitted where
  omitted : Separate
  attributableToOtherUnder879 : Bool
  deriving Repr,ToJson,FromJson
def ifOmitted (state : Bool) (x : Omitted) : Allocation :=
  let u := federalOmission x.omitted x.attributableToOtherUnder879
  if state then omission x.omitted else
    ⟨u.mustIncludeInsteadInOtherSpouse,u.secretaryMayRelieveWholeOrPart,u.secretaryMayDisallowBenefits⟩
def Duties (state : Bool) (x : Omitted) (a : Allocation) : Prop :=
  let f := x.omitted
  (a.shiftToOther ↔ f.notJoint ∧ f.communityOmission ∧ f.noReasonOrKnowledge ∧
     f.inequitableToInclude ∧ (state ∨ x.attributableToOtherUnder879)) ∧
  (a.mayRelieve ↔ f.inequitableTaxOrDeficiency ∧ ¬a.shiftToOther) ∧
  (a.mayDisallowCommunityBenefits ↔ f.actedSolelyEntitled ∧ ¬f.notifiedNatureAndAmountBeforeExtendedDueDate)
theorem obligatory_or_discretionary (state : Bool) (x : Omitted) (a : Allocation) :
  some (ifOmitted state x) = some a ↔ Duties state x a := by
  cases a
  cases state <;> simp [ifOmitted,Duties,federalOmission,omission,Definitions.shared] <;> grind

structure Standard where
  isTreasuryRuleUnder66c : Bool
  conflictsWithCode : Bool
  conflictsWithFTBRegulation : Bool
  liabilityAfterEffectiveDate : Bool
  liabilityUnpaidAsOfEffectiveDate : Bool
  deriving Repr,ToJson,FromJson
def priorityOfLaw (x : Standard) :=
 (regulation18534 x.isTreasuryRuleUnder66c x.conflictsWithCode x.conflictsWithFTBRegulation,
  amended18534 x.liabilityAfterEffectiveDate x.liabilityUnpaidAsOfEffectiveDate)
theorem two_instructions (x : Standard) (v : Bool × Bool) :
  some (priorityOfLaw x) = some v ↔
    (v.1 = true ↔ x.isTreasuryRuleUnder66c ∧ ¬x.conflictsWithCode ∧ ¬x.conflictsWithFTBRegulation) ∧
    (v.2 = true ↔ x.liabilityAfterEffectiveDate ∨ x.liabilityUnpaidAsOfEffectiveDate) := by
  cases v;simp [priorityOfLaw,regulation18534,amended18534];grind
def omittedGroup : Omitted := ⟨⟨true,true,true,true,true,false,false⟩,false⟩
end TaxLaw.ReceiptsLaw
