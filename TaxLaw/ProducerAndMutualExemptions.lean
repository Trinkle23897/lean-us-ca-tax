import TaxLaw.ExemptAnnualCompliance
namespace TaxLaw.EntityIncomeLaw
open Lean
structure CooperativeAmounts where
   marketsOnQuantityOrValueOrPurchasesAtCostPlusNecessaryExpenses : Bool
   salesForMembers : Nat
   salesForNonmemberProducers : Nat
   salesForUSOrAgencies : Nat
   purchasesForMembers : Nat
   purchasesForOutsideProducers : Nat
   purchasesForOtherNonmembers : Nat
   purchasesForUSOrAgencies : Nat
   hasStock : Bool
   qualifyingProducerOwnershipExcludingRestrictedPreferred : Bool
   fixedAnnualRateOnConsiderationBP : Option Nat
   stateLegalInterestRateBP : Nat
   reserveAbsentRequiredOrReasonablyNecessary : Bool
   distributesUnder1388j1 : Bool
   valueAddedAnimalProcessing : Bool
   deriving Repr,ToJson,FromJson

def producerCapital (x : CooperativeAmounts) :=
    !x.hasStock ||
       (x.qualifyingProducerOwnershipExcludingRestrictedPreferred && x.fixedAnnualRateOnConsiderationBP.isSome)

def producerAmounts (x : CooperativeAmounts) : TaxExempt.ProducerCoop :=
     ⟨x.marketsOnQuantityOrValueOrPurchasesAtCostPlusNecessaryExpenses,
       x.salesForMembers,x.salesForNonmemberProducers,x.purchasesForMembers,x.purchasesForOutsideProducers,
       x.purchasesForOtherNonmembers,producerCapital x,
         if x.hasStock then x.fixedAnnualRateOnConsiderationBP.getD 0 else 0,
         x.stateLegalInterestRateBP,x.reserveAbsentRequiredOrReasonablyNecessary⟩

structure ProducerResult where
    exemptSubjectToSubchapterTPartOne : Bool
    exemptForLawsReferringToExemption : Bool
    mustReferTo1388k : Bool
    deriving Repr,ToJson,DecidableEq

def farmer (s : CooperativeAmounts) : ProducerResult :=
    let yes := TaxExempt.farms (producerAmounts s)
    ⟨yes,yes,s.valueAddedAnimalProcessing⟩

def farmingConditions (q : CooperativeAmounts) :=
    q.marketsOnQuantityOrValueOrPurchasesAtCostPlusNecessaryExpenses ∧
    q.salesForNonmemberProducers≤q.salesForMembers ∧
    q.purchasesForOutsideProducers+q.purchasesForOtherNonmembers≤q.purchasesForMembers ∧
    20*q.purchasesForOtherNonmembers≤3*(q.purchasesForMembers+q.purchasesForOtherNonmembers+
           q.purchasesForOutsideProducers) ∧ q.reserveAbsentRequiredOrReasonablyNecessary ∧
     (q.hasStock → q.qualifyingProducerOwnershipExcludingRestrictedPreferred ∧
       ∃ n,q.fixedAnnualRateOnConsiderationBP=some n ∧ (n≤800 ∨ n≤q.stateLegalInterestRateBP))

theorem stock_reserve_and_trade (q : CooperativeAmounts) :
    TaxExempt.farms (producerAmounts q) ↔ farmingConditions q := by
    cases h : q.fixedAnnualRateOnConsiderationBP <;> cases st : q.hasStock <;>
      simp [TaxExempt.farms,producerAmounts,producerCapital,farmingConditions,h,st] <;> grind

theorem cooperative_exemption (q : CooperativeAmounts) (a : ProducerResult) :
    some (farmer q)=some a ↔
      (a.exemptSubjectToSubchapterTPartOne ↔ farmingConditions q) ∧
      a.exemptForLawsReferringToExemption=a.exemptSubjectToSubchapterTPartOne ∧
      a.mustReferTo1388k=q.valueAddedAnimalProcessing := by
   rw [←stock_reserve_and_trade];cases a;simp [farmer];grind

theorem disregard_government_and_allocation_method (q : CooperativeAmounts) (b : Bool) (n m : Nat) :
   farmer {q with distributesUnder1388j1:=b,salesForUSOrAgencies:=n,purchasesForUSOrAgencies:=m}=farmer q := rfl

structure InsurancePool where
    mutualShipownerProtectionAndIndemnity : Bool
    notOrganizedForProfit : Bool
    privateInurement : Bool
    receiptsApartFromTaxableCategories : Nat
    taxableIncomeInterest : Nat
    taxableIncomeDividends : Nat
    taxableIncomeRents : Nat
    deriving Repr,ToJson,FromJson
def shipPool (q : InsurancePool) :=
    if q.mutualShipownerProtectionAndIndemnity && q.notOrganizedForProfit && !q.privateInurement then
     some (q.receiptsApartFromTaxableCategories,
        q.taxableIncomeInterest+q.taxableIncomeDividends+q.taxableIncomeRents) else none

theorem insurance_and_taxable_investments (q : InsurancePool) (v : Nat × Nat) :
    shipPool q=some v ↔ q.mutualShipownerProtectionAndIndemnity ∧ q.notOrganizedForProfit ∧
     ¬q.privateInurement ∧ v.1=q.receiptsApartFromTaxableCategories ∧
     v.2=q.taxableIncomeInterest+q.taxableIncomeDividends+q.taxableIncomeRents := by
    cases v; simp [shipPool];grind

def producers (others : Nat) : CooperativeAmounts :=
   ⟨true,50000,50000,27000,51000,49000-others,others,55000,true,true,some 800,700,true,true,false⟩
end TaxLaw.EntityIncomeLaw
