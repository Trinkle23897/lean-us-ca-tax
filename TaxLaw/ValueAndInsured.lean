import TaxLaw.BenefitsRegister
import TaxLaw.DeathBenefits
namespace TaxLaw.ProtectedLaw
open Lean
open Proceeds
-- §101(a) and RTC §24302. One recent transfer, no
-- regulatory exception to the identification of the acquirer.
-- "Indirect" includes an interest in an entity holding the policy.
structure Acquirer where
 directlyOrIndirectlyAcquired : Bool
 substantialFamilyBusinessOrFinancialRelationshipApartFromPolicy : Bool
 actuallyPaid : Nat
 otherValuableConsideration : Nat
 laterPremiumsAndOther : Nat
 coveredInterestNotDeductible264a4 : Nat
 transferee : Transferee
 fullOrPartialCarryover : Bool
 deriving Repr,ToJson,FromJson

def acquired (x : Acquirer) : ValueTransfer :=
 let p:=x.actuallyPaid+x.otherValuableConsideration
 ⟨x.directlyOrIndirectlyAcquired && p>0,x.transferee,x.fullOrPartialCarryover,
  x.directlyOrIndirectlyAcquired && !x.substantialFamilyBusinessOrFinancialRelationshipApartFromPolicy,
  p+x.laterPremiumsAndOther+x.coveredInterestNotDeductible264a4⟩
def purchase (x : Acquirer) :=
 let t:=acquired x
 (t.reportablePolicySale, if restricted .federal t then some t.pricePlusPayments else none)
theorem policy_sale (x : Acquirer) (v : Bool × Option Nat) :
 some (purchase x)=some v ↔
 (v.1=true ↔ x.directlyOrIndirectlyAcquired ∧
   ¬x.substantialFamilyBusinessOrFinancialRelationshipApartFromPolicy) ∧
 (if x.directlyOrIndirectlyAcquired ∧ (x.actuallyPaid>0 ∨ x.otherValuableConsideration>0) ∧
     (v.1 ∨ (¬x.fullOrPartialCarryover ∧ x.transferee=.unrelated)) then
   v.2=some (x.actuallyPaid+x.otherValuableConsideration+x.laterPremiumsAndOther+x.coveredInterestNotDeductible264a4)
  else v.2=none) := by
 rcases v with ⟨b,v⟩
 simp [purchase,acquired,restricted,ExclusionLaw.sameAnswer b];grind

def Restriction (h : Holder) (x : ValueTransfer) : Prop :=
 x.valuable ∧ if h=.corporateCA then
   x.newOwner≠.insuredOwnerOrOfficerOfCorporation ∧ ¬x.carryoverBasis
 else x.reportablePolicySale ∨ (x.newOwner=.unrelated ∧ ¬x.carryoverBasis)
theorem acquisition_limit (h : Holder) (x : ValueTransfer) (v : Bool) :
 some (restricted h x)=some v ↔ (v=true ↔ Restriction h x) := by
 cases h <;> simp [restricted,Restriction,ExclusionLaw.sameAnswer v] <;> grind

deriving instance Repr, ToJson, FromJson for Surrender
def atMaturity (x : Surrender) :=
 if x.nondeathLifeAnnuityOrEndowment then some (recoverable x) else none
theorem no_second_recovery (x : Surrender) (v : Nat) :
 atMaturity x=some v ↔ x.nondeathLifeAnnuityOrEndowment ∧
 (if x.transfer.valuable ∧ x.transfer.newOwner≠.insuredOwnerOrOfficerOfCorporation ∧ ¬x.transfer.carryoverBasis
  then v=min (x.transfer.pricePlusPayments-x.alreadyUsed) x.amount
  else v=min (x.premiumsPaid-x.alreadyUsed) x.amount) := by
 simp [atMaturity,recoverable,purchaseLimit,restricted,Nat.min_comm];grind
def bought (substantial : Bool) : Acquirer :=
 ⟨true,substantial,10000,1000,7500,300,.insuredOwnerOrOfficerOfCorporation,true⟩
end TaxLaw.ProtectedLaw
