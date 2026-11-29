import TaxLaw.ApportionedUse
namespace TaxLaw.GoodsLaw
open Lean
open PurchaseTax (Cost)
open California (Date)

deriving instance Repr,ToJson,FromJson for Cost
-- Use §6225(c) to test registration and §6225(b) for the annual
-- return. Gross business receipts replace the cost test in 2029.
structure BuyerYear where
   year : Nat
   sellerPermitRequired : Bool
   retailerRegistrationRequired : Bool
   holderDirectPermit : Bool
   otherwiseRegistered : Bool
   annualGrossReceiptsFromBusiness : Nat
   distinctItems : List Cost
   deriving Repr,ToJson,FromJson
def annually (q : BuyerYear) := PurchaseTax.purchaser q.year q.sellerPermitRequired
    q.retailerRegistrationRequired q.holderDirectPermit q.otherwiseRegistered q.distinctItems
    q.annualGrossReceiptsFromBusiness
def registerBuyer (future : Bool) (x : BuyerYear) : Option (Option (Date × Nat)) :=
   if x.year < 2024 || future != decide (x.year ≥ 2029) then none
   else some (if SalesAct.qualified (annually x) then some (SalesAct.remit (annually x)).2 else none)
def RegisterNameAndPlaces (x : BuyerYear) :=
    ¬x.sellerPermitRequired ∧ ¬x.retailerRegistrationRequired ∧ ¬x.holderDirectPermit ∧
    ¬x.otherwiseRegistered ∧
       ((2024 ≤ x.year ∧ x.year ≤ 2028 ∧ 1000000 < (x.distinctItems.map PurchaseTax.count).sum) ∨
          (2029 ≤ x.year ∧ 10000000 ≤ x.annualGrossReceiptsFromBusiness))
def ReturnRemit (future : Bool) (x : BuyerYear) (d : Option (Date × Nat)) :=
    2024 ≤ x.year ∧ (future ↔ 2029 ≤ x.year) ∧
     ((RegisterNameAndPlaces x ∧ d = some (⟨x.year+1,4,15⟩,(x.distinctItems.map PurchaseTax.reported).sum)) ∨
      (¬RegisterNameAndPlaces x ∧ d = none))
theorem buyer_threshold (future : Bool) (x : BuyerYear) (d : Option (Date × Nat)) :
    registerBuyer future x = some d ↔ ReturnRemit future x d := by
    by_cases hy : 2024 ≤ x.year
    · obtain ⟨h,r⟩ := PurchaseTax.must_register x.year x.sellerPermitRequired x.retailerRegistrationRequired
              x.holderDirectPermit x.otherwiseRegistered x.distinctItems x.annualGrossReceiptsFromBusiness hy
      unfold registerBuyer ReturnRemit
      change SalesAct.qualified (annually x) ↔ RegisterNameAndPlaces x at h
      change (SalesAct.remit (annually x)).2 = _ at r
      rw [r,← h]
      grind
    · simp [registerBuyer,ReturnRemit,hy,Nat.lt_of_not_ge hy]
theorem counted_and_due (x : Cost) (n : Nat) :
    0 < n → ((PurchaseTax.count x = n ↔ x.priceCents = n ∧ x.subjectThisYear ∧
         ¬x.vehicleVesselOrAircraftChapter3_5 ∧ ¬x.paidToEngagedOrAuthorizedRetailer) ∧
          (PurchaseTax.reported x = n ↔ PurchaseTax.count x = n ∧ ¬x.reasonablyBelievedRequiredAndPaid)) := by
    unfold PurchaseTax.reported PurchaseTax.count;grind
end TaxLaw.GoodsLaw
