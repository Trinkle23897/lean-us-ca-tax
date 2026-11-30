import TaxLaw.SalesOfTransport
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Transport

def salesOnly (road : Bool) (x : Transaction) := if road then exempt82 x else exempt83 x

theorem sales_only_conditions (road : Bool) (x : Transaction) (v : Bool) :
 some (salesOnly road x) = some v ↔ (v ↔
   (if road then Transport.registered x.asset ∧ ¬ x.lease ∧ ¬ license x
    else x.inCA ∧ (identified x.asset ∨ craft x.asset) ∧
      ¬ x.sellerPermitRequiredForThisKind ∧
      (identified x.asset → ¬ x.licensedManufacturerRemanufacturerDealerDismantler ∧ ¬byDealer x) ∧
      (craft x.asset → ¬ x.brokerCollectsSalesTaxReimbursementBetweenPrivateParties))) := by
 cases road <;> simp [salesOnly,exempt82,exempt83,scope83,bar83] <;> grind

/-- §6284 preserves the Article 2 requirements despite either sales exemption. -/
def retainsPermitDuties (x : Transaction) :=
 x.sellerInBusinessOfThisKind && (exempt82 x || exempt83 x)

theorem permit_survives (x : Transaction) (v : Bool) :
 some (retainsPermitDuties x) = some v ↔
   (v ↔ x.sellerInBusinessOfThisKind ∧ (salesOnly true x ∨ salesOnly false x)) := by
 simp [retainsPermitDuties,salesOnly];grind

theorem related_parties (x : Related) (v : Bool) :
 some (exempt85 x) = some v ↔
   (v ↔ listed x.sale.asset ∧
    ((relative x.family ∧ ¬x.sale.sellerInBusinessOfThisKind) ∨
     ∃ t, x.trust=some t ∧ t.unrestrictedSellerRevocation ∧ t.beneficialOwnershipUnchanged ∧
      t.wholeReversion ∧ t.solePriceAssumesExistingLoan ∧ t.transferredItemSoleCollateral)) := by
 cases h : x.trust <;> simp [exempt85,Transport.family,toTrust,h] <;> grind

theorem seller_only_exemption_leaves_use (x : VehicleFlow.Buyer)
    (exc : salesOnly true x.related.sale || salesOnly false x.related.sale)
    (related : exempt85 x.related=false)
    (goingConcern : qualifyingTransfer x.related.sale.asset x.enterprise=false)
    (r : California.Sales.Receipt) :
    let b := VehicleFlow.summarize x r
    b.sellerSalesCents=0 ∧ b.purchaserUseCents=r.netCents ∧
     b.firstPayableStamp=some x.dateFirstUseAndSale.stamp := by
 simp only [salesOnly,Bool.false_eq_true,ite_true,ite_false] at exc
 simp [VehicleFlow.summarize,VehicleFlow.event,related,goingConcern,exc]

def privateBoat (broker : Bool) : Transaction :=
 {privateVehicle with asset := .vessel true,brokerCollectsSalesTaxReimbursementBetweenPrivateParties := broker}

def trustTransfer (additionalCollateral : Bool) : Related :=
 ⟨{privateVehicle with sellerInBusinessOfThisKind := true},.other,some ⟨true,true,true,true,!additionalCollateral⟩⟩
end TaxLaw.RetailTransactionsLaw
