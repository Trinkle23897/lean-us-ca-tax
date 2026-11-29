import TaxLaw.InjuredIndividual
namespace TaxLaw.ProtectedLaw
open Lean
open HealthPay
deriving instance Repr, ToJson, FromJson for HealthPay.Asset, HealthPay.Assignment, Care, HealthPay.Gift
deriving instance Repr, DecidableEq, ToJson for Funded

-- §130. A verified asset has no periodic payment amount
-- above the corresponding liability and matching periods.
def assetInTime (x : California.Date × HealthPay.Asset) :=
 if x.1.valid then some (funded x.1 x.2) else none
theorem either_side (x : California.Date × HealthPay.Asset) (v : Bool) :
 assetInTime x=some v ↔ x.1.valid ∧ (v=true ↔ x.2.stateLicensedAnnuityOrUSObligation ∧
  x.2.reasonablyRelatedDatesAndNoExcessPayment ∧ x.2.designatedToFund ∧ x.2.reductionAllocated≤x.2.cost ∧
  x.2.purchased.valid ∧ civilDay x.1 - civilDay x.2.purchased ≤ 60 ∧ civilDay x.2.purchased - civilDay x.1 ≤ 60) := by
 simp [assetInTime,funded,ExclusionLaw.sameAnswer v];grind
def undertaking (x : HealthPay.Assignment) :=
 if agreed x then some (reduced x) else none
theorem cost_and_disposal (x : HealthPay.Assignment) (v : Funded) :
 undertaking x=some v ↔ agreed x ∧
 v.excluded=min x.amountForAssumption (x.funding.map HealthPay.Asset.cost).sum ∧
 v.remainingBases=x.funding.map (fun a=>a.cost-a.reductionAllocated) ∧
 v.remainingBases.sum+v.excluded=(x.funding.map HealthPay.Asset.cost).sum ∧
 v.gainsOrdinary ∧ v.ignoreEnhancedCreditorRightsForTiming := by
 have h:=qualified_basis x
 cases v;simp [undertaking,reduced,HealthPay.credit] at *;grind
def fundDay (day : Nat) : HealthPay.Assignment :=
 ⟨⟨2025,1,1⟩,true,true,true,30000,[⟨true,true,true,⟨2025,3,day⟩,31000,30000⟩]⟩

-- §102. Aggregate gifts of income, income on property,
-- periodic amounts paid from income and Subchapter J.
-- Test §74(c) and §132(e) separately for employer transfers.
def giftPortion (x : Gift) :=
 if !x.giftBequestDeviseOrInheritance || x.incomePortionIncludingSubchapterJ>x.totalValue then none
 else some (giftPart x,x.transferredByOrForEmployerToEmployee)
theorem separate_property_and_income (p : Gift) (v : Nat × Bool) :
 giftPortion p=some v ↔ p.giftBequestDeviseOrInheritance ∧ p.incomePortionIncludingSubchapterJ≤p.totalValue ∧
  v.2=p.transferredByOrForEmployerToEmployee ∧
  (if v.2 then v.1=0 else v.1+p.incomePortionIncludingSubchapterJ=p.totalValue) := by
 cases v;simp [giftPortion,giftPart];grind

-- §131. Amounts, one per individual, after verifying
-- eligibility and identifying who is in the allowed groups.
def provider (c : Care) :=
 if !c.stateProgramQualifiedPayerPlacementInProvidersHome ||
   (c.difficulty && !c.designatedDifficultyAndAdditionalCareRequiredByState) then none
 else some (fosterAmount c)
theorem two_limits_on_care (x : Care) (v : Nat) :
 provider x=some v ↔ x.stateProgramQualifiedPayerPlacementInProvidersHome ∧
 (if x.difficulty then x.designatedDifficultyAndAdditionalCareRequiredByState ∧
    v=(x.age19up.take 5).sum+(x.under19.take 10).sum
  else v=x.under19.sum+(x.age19up.take 5).sum) := by
 cases g:x.difficulty <;> simp [provider,g,fosterAmount] <;> grind
def eleven (difficulty : Bool) : Care := ⟨true,true,difficulty,List.replicate 11 1000,List.replicate 6 500⟩
end TaxLaw.ProtectedLaw
