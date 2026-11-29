import TaxLaw.HouseholdTitles
import TaxLaw.StateChoice
namespace TaxLaw.Assess
open Lean
-- Only substitutions under §17021.7. They do not amend federal status.
inductive Part where
  | ten | returns10p2 | rights10p7 | eleven | other
  deriving Repr,ToJson,FromJson,DecidableEq
inductive HealthUse where
  | b105 | a106 | l162 | n162 | a213 | dependentOrFamilyInThese | other
  deriving Repr,ToJson,FromJson,DecidableEq
-- The illustrative list is open. Federal qualification needs separate evidence.
inductive AccountKind where
  | ira408 | msa220 | tuition529 | education530 | otherIndividualAccountPlanOrArrangement
  deriving Repr,ToJson,FromJson,DecidableEq
structure PartnerFacts where
  startYear : Nat
  relationshipCurrentOrFormer297 : Bool
  former : Bool
  partOrCodeAppliedFor : Part
  healthUse : HealthUse
  entityClassificationWouldDiffer : Bool
  planOtherwise401aWouldLoseQualification : Bool
  accountExemptChapter1WouldLoseQualification : Option AccountKind
  otherwiseProvided : Bool
  deriving Repr,ToJson,FromJson
inductive Substitution where
  | spouse | formerSpouse | excluded | outOfScope
  deriving DecidableEq,Repr,ToJson
def medical (p : PartnerFacts) :=
  p.relationshipCurrentOrFormer297 && !p.former && 2002 ≤ p.startYear &&
    p.partOrCodeAppliedFor == .ten && p.healthUse != .other
def expanded (p : PartnerFacts) :=
  p.relationshipCurrentOrFormer297 && 2007 ≤ p.startYear && p.partOrCodeAppliedFor != .other
def barsPartner (p : PartnerFacts) :=
  p.planOtherwise401aWouldLoseQualification || p.accountExemptChapter1WouldLoseQualification.isSome ||
    (p.entityClassificationWouldDiffer && [.ten,.returns10p2,.eleven].contains p.partOrCodeAppliedFor)
def substitution (p : PartnerFacts) : Option Substitution :=
  if expanded p then
    if p.otherwiseProvided || (barsPartner p && (p.former || medical p)) then none
    else if barsPartner p then some .excluded else some (if p.former then .formerSpouse else .spouse)
  else some (if medical p then .spouse else .outOfScope)
def Medical (p : PartnerFacts) :=
   p.relationshipCurrentOrFormer297 ∧ ¬p.former ∧ 2002 ≤ p.startYear ∧
     p.partOrCodeAppliedFor = .ten ∧ p.healthUse ≠ .other
def GeneralPartner (p : PartnerFacts) :=
   p.relationshipCurrentOrFormer297 ∧ 2007 ≤ p.startYear ∧ p.partOrCodeAppliedFor ≠ .other
def Disqualifies (p : PartnerFacts) :=
   p.planOtherwise401aWouldLoseQualification ∨ p.accountExemptChapter1WouldLoseQualification ≠ none ∨
     (p.entityClassificationWouldDiffer ∧ (p.partOrCodeAppliedFor = .ten ∨
       p.partOrCodeAppliedFor = .returns10p2 ∨ p.partOrCodeAppliedFor = .eleven))
def PartnerRule (p : PartnerFacts) : Substitution → Prop
  | .outOfScope => ¬GeneralPartner p ∧ ¬Medical p
  | .spouse => (¬GeneralPartner p ∧ Medical p) ∨
               (GeneralPartner p ∧ ¬p.otherwiseProvided ∧ ¬Disqualifies p ∧ ¬p.former)
  | .formerSpouse => GeneralPartner p ∧ ¬p.otherwiseProvided ∧ ¬Disqualifies p ∧ p.former
  | .excluded => GeneralPartner p ∧ ¬p.otherwiseProvided ∧ Disqualifies p ∧ ¬p.former ∧ ¬Medical p
theorem who_is_substituted (p : PartnerFacts) (m : Substitution) :
    substitution p = some m ↔ PartnerRule p m := by
  have a : medical p ↔ Medical p := by simp [Medical,medical,and_assoc]
  have b : expanded p ↔ GeneralPartner p := by simp [GeneralPartner,expanded,and_assoc]
  have d : barsPartner p ↔ Disqualifies p := by
    cases e : p.accountExemptChapter1WouldLoseQualification <;> simp [barsPartner,Disqualifies,e]
  cases m <;> simp only [PartnerRule,←a,←b,←d,substitution] <;> grind
theorem status_changes_in_state :
    substitution ⟨2025,true,false,.ten,.other,false,false,none,false⟩ = some .spouse ∧
      Community.federalStatus .registeredJointCA = .single ∧
      Community.stateStatus .registeredJointCA = .mfj := by decide +kernel
end TaxLaw.Assess
