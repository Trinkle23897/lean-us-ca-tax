import TaxLaw.SitusOfRental
namespace TaxLaw.GoodsLaw
open Lean
open Leases
def PaidOnAcquisition (r : Rental) :=
    let transferred := r.predecessor = .transfer6006point5b ∨ r.predecessor = .byWillOrSuccession
    (r.sameFormAtLessor ∨ (transferred ∧ r.sameFormAtPredecessor)) ∧
     (r.lessorPaidSalesReimbursementOrUseBasedOnPurchase ∨
       (transferred ∧ r.predecessorPaidSalesReimbursementOrUseBasedOnPurchase))
def RentalExcluded (r : Rental) :=
     (r.goods = .linen true ∨ r.goods = .furnishings true ∨
       (∃ e, r.goods = .transport e true ∧ Transporting e) ∨
       (∃ a b, r.goods = .mobilehome a b ∧ (¬a ∨ b))) ∨
      (¬r.privateVideoCassetteTapeDiscWithoutRights ∧
       (r.goods = .motionPicture ∨ PaidOnAcquisition r))
theorem acquisition_or_type (r : Rental) : exceptRent r ↔ RentalExcluded r := by
   have a : acquisitionTax r ↔ PaidOnAcquisition r := by
      cases k : r.predecessor <;> simp [k,acquisitionTax,PaidOnAcquisition]
   have m (e : TransportEquipment) : mobile e ↔ Transporting e :=
     (transport_category_or_component e (mobile e)).1 rfl
   cases k : r.goods <;> simp [RentalExcluded,exceptRent,exceptType,k,a,m] <;> grind
-- Some transactions have several independent grounds. One
-- nonapplicable ground need not defeat another applicable one.
def Ground (purchase : Bool) : Event → Prop
    | .lease r => ¬RentalExcluded r
    | .possession b => b
    | .workForConsumerWithSuppliedMaterials b c => ¬purchase ∨ b ∨ c
    | .clubOrFraternalProvision | .foodDrink => ¬purchase
    | .titleExchangeBarter | .titleRetainedForPrice | .specialOrderOrPublication => True
theorem each_ground (b : Bool) (k : Event) : includesBy b ⟨true,k⟩ ↔ Ground b k := by
   cases k <;> simp [includesBy,base,general,exception,Ground,←acquisition_or_type,or_assoc]
structure EventList where
  property : Object
  consideration : Bool
  statutoryGrounds : List Event
  deriving Repr,ToJson,FromJson
def definition (purchase : Bool) (x : EventList) :=
   tangible x.property && x.consideration && x.statutoryGrounds.any fun k => includesBy purchase ⟨true,k⟩
def UnderTest (buy : Bool) (x : EventList) :=
    x.consideration ∧ x.property.personalProperty ∧ (∃ s, s ∈ x.property.perceptible) ∧
        ∃ k ∈ x.statutoryGrounds, Ground buy k
theorem transfer_alternatives (buy : Bool) (x : EventList) (v : Bool) :
   some (definition buy x) = some v ↔ Identifies (UnderTest buy x) v := by
   have t := (by_sense x.property (tangible x.property)).mp rfl
   unfold Identifies at t
   apply answers;simp [definition,UnderTest,each_ground,t];grind
structure ChemicalUnit where
   leaseOfChemicalToiletUnit : Bool
   originalTaxPaid : Bool
   sameForm : Bool
   rentCents : Nat
   deriving Repr,ToJson,FromJson
def rentalMeasure (x : ChemicalUnit) := if x.leaseOfChemicalToiletUnit then some x.rentCents else none
theorem must_use_rent (x : ChemicalUnit) (y : Option Nat) :
    some (rentalMeasure x) = some y ↔
   (x.leaseOfChemicalToiletUnit ∧ y = some x.rentCents) ∨ (¬x.leaseOfChemicalToiletUnit ∧ y = none) := by
  unfold rentalMeasure;grind
end TaxLaw.GoodsLaw
