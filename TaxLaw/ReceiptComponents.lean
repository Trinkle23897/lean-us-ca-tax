import TaxLaw.IsolatedTransfers
namespace TaxLaw.GoodsLaw
open Lean
open Shops (LevyKind Royalties Returned)
-- All amounts in this account are disjoint cents. A federal
-- retail levy here means only one imposed on retail sales.
def SeparatelyExcluded : LevyKind → Prop
  | .usRetailOrUse | .caDiesel31 => True
  | .local ok | .vehicleHomeCoach ok => ok
  | .tribe percentage compliance => percentage ∧ compliance
  | .manufacturerExcise code proof => code ∧ proof
  | .caPart2 | .other => False
theorem statutory_tax_lines (k : LevyKind) : Shops.excludedLevy k ↔ SeparatelyExcluded k := by
    cases k <;> simp [Shops.excludedLevy,SeparatelyExcluded]
def assessableTaxes (xs : List (LevyKind × Nat)) :=
     (xs.filter fun r => !Shops.excludedLevy r.1).map Prod.snd |>.sum
theorem additive_lines (xs : List (LevyKind × Nat)) :
    (xs.map fun (kind,n) => if Shops.excludedLevy kind then 0 else n).sum = assessableTaxes xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    obtain ⟨c,n⟩ := r;cases h : Shops.excludedLevy c <;> simp_all [assessableTaxes]
def PhysicalValue (x : Royalties) (n : Nat) :=
   let rights := x.agreementHolderAssignsOrLicensesPatentOrCopyrightToMakeSellProductOrUseProcess
   (¬rights ∧ n = x.fullAmountIncludingIntangible) ∨
    (rights ∧ (x.reasonableSeparatePhysical = some n ∨
       (x.reasonableSeparatePhysical = none ∧ x.comparablePriorThirdPartySeparate = some n) ∨
       (x.reasonableSeparatePhysical = none ∧ x.comparablePriorThirdPartySeparate = none ∧
                        n = 2*x.materials+2*x.labor)))
theorem values_in_order (x : Royalties) (v : Nat) : Shops.valued x = v ↔ PhysicalValue x v := by
   cases r : x.reasonableSeparatePhysical <;> cases a : x.comparablePriorThirdPartySeparate <;>
       simp [PhysicalValue,Shops.valued,a,r] <;> grind
def FullReturn (r : Returned) :=
   r.cashOrCredit+r.validRestockOrHandling = r.propertyPrice ∧
       ∀ c, r.mandatoryReplacementPrice = some c → c ≤ r.propertyPrice
def ReturnsMeasure (r : Returned) (n : Nat) :=
  (FullReturn r ∧ n = r.propertyPrice) ∨ (¬FullReturn r ∧ n = 0)
theorem return_with_cost (r : Returned) (c : Nat) :
    Shops.excludeReturn r = c ↔ ReturnsMeasure r c := by
   cases m : r.mandatoryReplacementPrice <;> simp [Shops.excludeReturn,ReturnsMeasure,FullReturn,m] <;> grind
def DirectExclusion (p : Retail.Price) :=
   p.separatelyStatedDirectShipment ∧ (p.retailerTransportOrDeliveredPrice → p.afterSale)
theorem cap_shipping (p : Retail.Price) (f : Nat) :
   Retail.freightExclusion p = f ↔
     (DirectExclusion p ∧ f = min p.freight p.reasonableChargeOrCarrierCost) ∨
     (¬DirectExclusion p ∧ f = 0) := by
   unfold Retail.freightExclusion DirectExclusion;grind
end TaxLaw.GoodsLaw
