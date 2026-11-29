import TaxLaw.CareConsumerRequirements
namespace TaxLaw.DefinitionLaw
open Lean
/-- Elapsed days count after approval or written request. These
    are ticks per date on which the requirement has actually come
    due. The relevant failure days are established separately. -/
structure DenialAnswer where
 writtenReasonsAfterDays : Option Nat
 allDirectInformationAfterDays : Option Nat
 deriving Repr,ToJson,FromJson
structure Servicing where
  checks : Compliance
  approvedApplication : Bool
  contractOrGroupCertificateDeliveredAfterDays : Option Nat
  writtenRequestAfterDenial : Option DenialAnswer
  deriving Repr,ToJson,FromJson
def soon (limit : Nat) (after : Option Nat) := after.any (· ≤ limit)
def onTime (x : Servicing) :=
 let c:=x.checks
 offeringRules.all (fulfills c) &&
 (!x.approvedApplication || soon 30 x.contractOrGroupCertificateDeliveredAfterDays ||
                  c.stricterAnalogousStateRulesMet.contains .timelyDelivery) &&
 (x.writtenRequestAfterDenial.all (fun a =>
    soon 60 a.writtenReasonsAfterDays && soon 60 a.allDirectInformationAfterDays) ||
                 c.stricterAnalogousStateRulesMet.contains .denialResponse)
theorem delivered_on_both (x : Servicing) (v : Bool) :
 some (onTime x)=some v ↔
 (v=true ↔ (∀ k∈offeringRules,Meets x.checks k) ∧
   (x.approvedApplication → .timelyDelivery∈x.checks.stricterAnalogousStateRulesMet ∨
     ∃ d≤30,x.contractOrGroupCertificateDeliveredAfterDays=some d) ∧
   (.denialResponse∈x.checks.stricterAnalogousStateRulesMet ∨
     ∀ a, x.writtenRequestAfterDenial=some a → (∃ d≤60,a.writtenReasonsAfterDays=some d) ∧
                                                 (∃ d≤60,a.allDirectInformationAfterDays=some d))) := by
 have s (n : Nat) (o : Option Nat) : soon n o=true ↔ ∃ d≤n, o=some d := by cases o <;> simp [soon]
 rw [Option.some.injEq,Bool.eq_iff_iff,iff_comm]
 simp only [onTime,List.all_eq_true,alternative_for_each,Bool.and_eq_true,Bool.or_eq_true,s]
 cases x.writtenRequestAfterDenial <;> simp [s] <;>grind
def decisionReported (days : Nat) : Servicing :=
 ⟨protectedEx,true,some 30,some ⟨some 45,some days⟩⟩
end TaxLaw.DefinitionLaw
