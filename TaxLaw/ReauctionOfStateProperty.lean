import TaxLaw.TaxSaleProceeds
import TaxLaw.PropertyWithholdingOrders
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure SupplierResale where
  acquiredByState : Bool
  seizedAndSoldForSuppliersDelinquentTax : Bool
  generalServicesConsent : Bool
  advertised : Option Date
  hasCountyNewspaper : Bool
  publishedInPropertyCountyGeneralCirculation : Bool
  postedInPublicPlacesInPropertyCounty : Nat
  day : Date
  controllerOrAuthorizedRepresentative : Bool
  sold : Bool
  realProperty : Bool
  instrumentDelivered : Bool
  proceeds : Nat
  expenses : Nat
  supplierDueUnderPart : Nat
  deriving Repr, ToJson, FromJson
def mayResellSupplierProperty (q : SupplierResale) :=
  q.acquiredByState && q.seizedAndSoldForSuppliersDelinquentTax && q.generalServicesConsent
def resoldWithAdvertisement (q : SupplierResale) :=
  q.day.valid && q.advertised.any fun a =>
     let tenth := California.Statute.plusDays 10 a
     a.valid && (if q.hasCountyNewspaper then
        q.publishedInPropertyCountyGeneralCirculation && tenth.stamp ≤ q.day.stamp
       else q.postedInPublicPlacesInPropertyCounty ≥ 3 && tenth == q.day)
def resaleExpenses (q : SupplierResale) := min q.expenses q.proceeds
def resaleApplied (q : SupplierResale) := min q.supplierDueUnderPart (q.proceeds-resaleExpenses q)
def resaleRemainder (q : SupplierResale) := q.proceeds-resaleExpenses q-resaleApplied q
def stateVehicleResaleRows (src : String) (q : SupplierResale) : Plan Effect :=
  let may := mayResellSupplierProperty q
  let sold := may && q.day.valid && q.controllerOrAuthorizedRepresentative && q.sold
  let payable (purpose : String) (amount : Nat) :=
    [clause sold False (Effect.instruction purpose),clause sold False (.cents amount)]
  ⟨src,if src == "7931" then [directRow may "Controller may resell any part privately or at public auction."]
       else if src == "7932" then [[
         clause may False (.instruction "Controller may advertise by a county publication at least ten days before sale, or post in three county public places ten days prior if no county paper."),
         clause (may && q.advertised.isSome && !resoldWithAdvertisement q) False (.review "Check date and place of the optional advertisement.")]]
       else if src == "7933" then [directRow may "Controller or authorized representative conducts sale. Controller may reject any or all bids."]
       else if src == "7934" then [directRow sold "Controller shall distribute proceeds in this order.",
           payable "Sale expenses." (resaleExpenses q),payable "Supplier liabilities under this part." (resaleApplied q),
           payable "Remainder to state General Fund." (resaleRemainder q)]
       else [[
         clause sold False (.instruction ("Controller delivers the " ++ Merchants.instrument q.realProperty ++ " to the purchaser.")),
         clause (sold && q.instrumentDelivered) False (.instruction "Title vests free of existing liens for amounts due under this part.")]]⟩
def reauctionExample : SupplierResale :=
  ⟨true,true,true,some ⟨2025,8,15⟩,false,false,3,⟨2025,8,25⟩,true,true,false,true,2000,80,1180⟩
theorem resale_conservation (q : SupplierResale) :
    resaleExpenses q + resaleApplied q + resaleRemainder q = q.proceeds := by
  unfold resaleRemainder resaleApplied resaleExpenses
  omega

structure ReliefPaymentAccount where
  actionDate : Date
  liabilityPart : String
  dueUnder10878 : Bool
  attributableToWIC8161Cents : Nat
  order : Option HouseholdCreditsLaw.PropertyOrder
  deriving Repr, ToJson, FromJson
def reliefWindow (d : Date) := d.valid && d.stamp ≥ 20220630 && d.stamp < 20270101
def excludedReliefPayment (q : ReliefPaymentAccount) :=
  if reliefWindow q.actionDate && (coveredFranchisePart q.liabilityPart || q.dueUnder10878) then
    q.attributableToWIC8161Cents else 0
def afterReliefProtection (q : ReliefPaymentAccount) : Option Nat := do
  let p ← q.order
  guard (p.served == q.actionDate && HouseholdCreditsLaw.noticeEffective p &&
      excludedReliefPayment q ≤ p.assetsControlledCents)
  let left := p.assetsControlledCents - excludedReliefPayment q
  return HouseholdCreditsLaw.propertyHeld {p with assetsControlledCents := left}
def excludedReliefRows (src : String) (q : ReliefPaymentAccount) : Plan Effect :=
  let protectedCents := excludedReliefPayment q
  let orderCents := afterReliefProtection q
  ⟨src,[[
     clause (protectedCents > 0) False (.instruction "WIC §8161 payments exempt from withholding or levy notwithstanding §§18670 and 18671."),
     clause (protectedCents > 0) False (.cents protectedCents),
     clause (protectedCents > 0 && orderCents.isSome) False (.instruction "Recomputed property hold after this exclusion."),
     clause (protectedCents > 0 && orderCents.isSome) False (.cents (orderCents.getD 0)),
     clause (protectedCents > 0 && q.order.isSome && orderCents.isNone) False
       (.review "Verify order service date, effectiveness and protected balance in the controlled account.")],
    [clause (reliefWindow q.actionDate) False (.deadline ⟨2027,1,1⟩),
     clause (q.actionDate.valid && q.actionDate.stamp ≥ 20270101) False (.instruction "Section repealed.")]]⟩
def reliefAccount : ReliefPaymentAccount :=
  ⟨⟨2025,3,6⟩,"10",false,45000,
   some {HouseholdCreditsLaw.depositOrder .personal with assetsControlledCents := 80000}⟩
theorem sunset_and_mixed_account :
    afterReliefProtection reliefAccount = some 35000 ∧
    excludedReliefPayment {reliefAccount with actionDate := ⟨2026,12,31⟩} = 45000 ∧
    excludedReliefPayment {reliefAccount with actionDate := ⟨2027,1,1⟩} = 0 :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
