import TaxLaw.OwnersForServices
namespace TaxLaw.BarrierLaw
open Lean
open California.Enterprise (Factor)
-- Employee-owner sets and "substantially" are findings under
-- three different definitions. The use of any stock in (j)(2)
-- still requires >10% of company value in the hands of the set.
structure Client where
 principallyServices : Bool
 substantiallyByOwnersUnder269a : Bool
 substantiallyByOwnersUnder465 : Bool
 substantiallyByOwnersUnder469 : Bool
 aggregateEmployeeOwners469 : Factor
 oneClientIncluding144a3Related : Bool
 principalBenefitAvoidingFederalIncomeTax : Bool
 principalBenefitAvoidingCaliforniaPIT : Bool
 allocationNecessaryUnder269a : Bool
 ownershipServiceAndPurposeFindingsComplete : Bool
 deriving Repr,ToJson,FromJson
structure CompanyClass where
 mayAllocate : Bool
 personalService465 : Bool
 personalService469 : Bool
 deriving Repr,DecidableEq,ToJson
def serviceType (ca : Bool) (q : Client) : Option CompanyClass :=
 let f:=q.aggregateEmployeeOwners469
 let purpose:=if ca then q.principalBenefitAvoidingCaliforniaPIT else q.principalBenefitAvoidingFederalIncomeTax
 if q.ownershipServiceAndPurposeFindingsComplete && properPart f then some
   ⟨q.principallyServices && q.substantiallyByOwnersUnder269a && q.oneClientIncluding144a3Related &&
     purpose && q.allocationNecessaryUnder269a,
    q.principallyServices && q.substantiallyByOwnersUnder465,
    Conditional.service469 (q.principallyServices && q.substantiallyByOwnersUnder469) f.here f.total⟩
 else none
theorem three_definitions (ca : Bool) (q : Client) (v : CompanyClass) :
 serviceType ca q=some v ↔
 q.ownershipServiceAndPurposeFindingsComplete ∧ properPart q.aggregateEmployeeOwners469 ∧
 (v.mayAllocate ↔ q.principallyServices ∧ q.substantiallyByOwnersUnder269a ∧
     q.oneClientIncluding144a3Related ∧ q.allocationNecessaryUnder269a ∧
     ((ca ∧ q.principalBenefitAvoidingCaliforniaPIT) ∨ (¬ca ∧ q.principalBenefitAvoidingFederalIncomeTax))) ∧
 (v.personalService465 ↔ q.principallyServices ∧ q.substantiallyByOwnersUnder465) ∧
 (v.personalService469 ↔ q.principallyServices ∧ q.substantiallyByOwnersUnder469 ∧
      q.aggregateEmployeeOwners469.total<10*q.aggregateEmployeeOwners469.here) := by
 rcases v with ⟨a,b,c⟩
 have e (target actual : Bool) : actual=target ↔ (target=true ↔ actual=true) := by
   cases target <;>cases actual <;>decide
 cases ca <;>simp [serviceType,Conditional.service469,e a,e b,e c, and_assoc] <;>grind
def practitioner (n : Nat) : Client :=
 ⟨true,n>1000,n>500,n>0,⟨n,10000⟩,true,true,false,true,true⟩
end TaxLaw.BarrierLaw
