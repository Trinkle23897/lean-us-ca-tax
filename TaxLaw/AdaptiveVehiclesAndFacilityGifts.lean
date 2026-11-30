import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products California

structure AdaptedCar where
 sold : Date
 totalCents : Nat
 adaptation : Modification
 deriving Repr,ToJson,FromJson

def benefitAvailable (x : AdaptedCar) :=
 x.adaptation.normallyQualified || (x.adaptation.burn3901 &&
   20200701 ≤ x.sold.stamp && x.sold.stamp < 20300701)

def modificationBase (x : AdaptedCar) :=
 if x.sold.valid && x.adaptation.attributableCents ≤ x.totalCents
 then some (modified x.sold x.totalCents x.adaptation) else none

theorem exempt_adaptation (x : AdaptedCar) (v : Nat) :
 modificationBase x=some v ↔ x.sold.valid ∧ x.adaptation.attributableCents≤x.totalCents ∧
   v≤x.totalCents ∧ v=(if ¬benefitAvailable x then 0 else if x.adaptation.partsUsedDirectly
       then x.totalCents else if x.adaptation.completeVehicleSoldToEligibleForPlacard
       then x.adaptation.attributableCents else 0) := by
 simp [modificationBase,benefitAvailable,modified];grind

def accessibleSale (whenSold : Date) : AdaptedCar :=
 ⟨whenSold,5000000,⟨false,true,false,true,320000⟩⟩

deriving instance Repr,ToJson,FromJson for FacilityGift

structure MilitaryGift where
 purchaseFacts : FacilityGift
 costCents : Nat
 unqualifiedUse : Option Date
 deriving Repr,ToJson,FromJson

def approvedSupply (x : MilitaryGift) :=
 let g := x.purchaseFacts
 g.purchase.valid && g.acceptedOffer.valid && g.acceptedSite.valid &&
 (x.unqualifiedUse.isSome == g.laterDiversion) &&
 x.unqualifiedUse.all (fun d=> d.valid && g.purchase.stamp≤d.stamp)

inductive SupplyLiability where
 | notExempt | exemptWhenBought
 | certificateMisuseWithInterest (deemedSaleDay grossReceiptsCents : Nat)
 deriving DecidableEq, Repr, ToJson

def certificateMisuse (x : MilitaryGift) :=
 if x.purchaseFacts.certificateFurnishedAndRetained then
    x.unqualifiedUse.map (fun d=>SupplyLiability.certificateMisuseWithInterest d.stamp x.costCents)
 else none

def suppliesForGift (x : MilitaryGift) :=
 if !approvedSupply x then none
 else if constructionExempt x.purchaseFacts
 then some ((certificateMisuse x).getD .exemptWhenBought)
 else some .notExempt

def QualifiedSupply (x : MilitaryGift) : Prop :=
 let g := x.purchaseFacts
 20190101≤g.purchase.stamp ∧ g.purchase.stamp<20250101 ∧
 g.acceptedOffer.stamp<g.purchase.stamp ∧ g.purchase.stamp≤g.acceptedSite.stamp ∧
 g.qualifying501c3OrBuilder ∧ g.necessaryIncorporatedGiftToSpecifiedCAMilitaryFacility ∧
 (g.retailerSubject → g.certificateFurnishedAndRetained)

theorem veteran_facility_donation (x : MilitaryGift) (v : SupplyLiability) :
 suppliesForGift x=some v ↔ approvedSupply x ∧
    ((¬QualifiedSupply x ∧ v = .notExempt) ∨ (QualifiedSupply x ∧
        v=(certificateMisuse x).getD .exemptWhenBought)) := by
 have entitled : constructionExempt x.purchaseFacts ↔ QualifiedSupply x := by
    simp [constructionExempt,QualifiedSupply];grind
 simp [suppliesForGift,entitled];grind

def facilityUse (late : Bool) : MilitaryGift :=
 let d := if late then Date.mk 2025 1 1 else Date.mk 2024 12 30
 ⟨⟨d,⟨2024,8,2⟩,⟨2025,3,31⟩,true,true,true,true,!late⟩,37500,
    if late then none else some ⟨2024,12,31⟩⟩
end TaxLaw.SaleExemptionsLaw
