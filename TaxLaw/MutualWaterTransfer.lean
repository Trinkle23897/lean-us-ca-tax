import TaxLaw.InsurerConditions
namespace TaxLaw.EntityIncomeLaw
open Lean
/-- The denominator covers the year immediately preceding commencement
    and the entire transfer period. -/
structure WaterCompany where
    established : California.Date
    legalOrBeneficialTitleVests : California.Date
    mutual501c12TaxableInCalifornia : Bool
    statutoryCommunityServicesDistrict : Bool
    substantiallyAllForAssumptionOfServiceLiability : Bool
    periodConfirmed : Bool
    memberContributionsForLossesAndExpenses : Nat
    totalIncome : Nat
    deriving Repr, ToJson, FromJson

def waterReviewed (k : WaterCompany) :=
   k.established.valid && k.legalOrBeneficialTitleVests.valid &&
    k.established.stamp ≤ k.legalOrBeneficialTitleVests.stamp &&
    k.periodConfirmed && k.totalIncome > 0 && k.memberContributionsForLossesAndExpenses ≤ k.totalIncome

def eligibleWater (k : WaterCompany) :=
    Reorg.specialWater ⟨k.established.stamp,k.mutual501c12TaxableInCalifornia,
    k.statutoryCommunityServicesDistrict,k.substantiallyAllForAssumptionOfServiceLiability,
    k.legalOrBeneficialTitleVests.stamp,k.memberContributionsForLossesAndExpenses,k.totalIncome⟩

def transferExempt (k : WaterCompany) :=
   if waterReviewed k then some (eligibleWater k) else none

theorem assumption_of_service (x : WaterCompany) (b : Bool) :
   transferExempt x=some b ↔ waterReviewed x ∧
      (b ↔ x.established.stamp < 19770926 ∧ x.legalOrBeneficialTitleVests.stamp ≤ 20080101 ∧
       x.mutual501c12TaxableInCalifornia ∧ x.statutoryCommunityServicesDistrict ∧
       x.substantiallyAllForAssumptionOfServiceLiability ∧
       17*x.totalIncome ≤ 20*x.memberContributionsForLossesAndExpenses) := by
     cases b <;> simp [transferExempt,eligibleWater,Reorg.specialWater] <;> grind

def waterIncome (member : Nat) : WaterCompany :=
    ⟨⟨1977,9,25⟩,⟨2008,1,1⟩,true,true,true,true,member,100000⟩
end TaxLaw.EntityIncomeLaw
