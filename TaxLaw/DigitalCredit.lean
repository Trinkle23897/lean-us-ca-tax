import TaxLaw.DigitalThreshold
namespace TaxLaw.GoodsLaw
open Lean
open VehicleFlow (Share)
structure NewCredit where
   claim : MultiState
   forRetailSale : Bool
   digitalTransferredElectronicallyOrAccessedRemotely : Bool
   retailerPaidSalesTaxToOtherStateLocalOrDCAtSaleOnSameProduct : Nat
   partOfSalesAmountForEarlierLeasePeriods : Nat
   deriving Repr,ToJson,FromJson
inductive Relief where
   | useShares (amounts : Share)
   | saleAmount (credit : Nat)
   deriving Repr,ToJson,DecidableEq
-- In the sales branch the state amount represents Chapter 2.
def allThree (x : NewCredit) := levies {x.claim.coveredLeviesOnUse with section37021 := 0}
def paidAtSale (x : NewCredit) :=
   x.retailerPaidSalesTaxToOtherStateLocalOrDCAtSaleOnSameProduct -
       if x.claim.periodicRentalHere then x.partOfSalesAmountForEarlierLeasePeriods else 0
def reviewedLevy (z : NewCredit) :=
   inEdition true z.claim.firstInState && (if z.forRetailSale then
   z.partOfSalesAmountForEarlierLeasePeriods ≤ z.retailerPaidSalesTaxToOtherStateLocalOrDCAtSaleOnSameProduct
     else z.claim.distinctTaxesOnSamePurchase.all fun p =>
        p.tax.paidOn.valid && p.partOnPeriodicRentForEarlierPeriod ≤ p.tax.cents)
def digitalAllowance (z : NewCredit) : Option Relief :=
   if !reviewedLevy z then none else
   if z.forRetailSale then some (.saleAmount (if z.digitalTransferredElectronicallyOrAccessedRemotely
     then min (VehicleFlow.total (allThree z)) (paidAtSale z) else 0))
   else some (.useShares (VehicleFlow.distribute (allThree z) (pool z.claim)))
def NewTaxOffset (q : NewCredit) : Relief → Prop
 | .saleAmount c => q.forRetailSale ∧
    (if q.digitalTransferredElectronicallyOrAccessedRemotely then
       c ≤ paidAtSale q ∧ c ≤ VehicleFlow.total (allThree q) ∧
          (c=paidAtSale q ∨ c=VehicleFlow.total (allThree q)) else c=0)
 | .useShares s => ¬q.forRetailSale ∧ s.allowed = min (VehicleFlow.total (allThree q)) (pool q.claim) ∧
    s.denominator = max 1 (VehicleFlow.total (allThree q)) ∧ s.other37021=0 ∧
    s.chapter3 = s.allowed*q.claim.coveredLeviesOnUse.taxChapter3 ∧
    s.local1point5 = s.allowed*q.claim.coveredLeviesOnUse.part1point5 ∧
    s.district1point6 = s.allowed*q.claim.coveredLeviesOnUse.part1point6
theorem three_levies_only (q : NewCredit) (r : Relief) :
    digitalAllowance q = some r ↔ reviewedLevy q ∧ NewTaxOffset q r := by
    cases r with
    | saleAmount => simp [digitalAllowance,NewTaxOffset]; grind
    | useShares s =>
      cases s; simp [digitalAllowance,NewTaxOffset,VehicleFlow.distribute,allThree,levies];grind
end TaxLaw.GoodsLaw
