import TaxLaw.TaxableRemainder
import TaxLaw.LoanExempt
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Shops Products
deriving instance Repr,ToJson,FromJson for Chapter,FixedLease,Outbound,ExportedCar

/-! The facts refer to the side of the transaction specified by
the grant. For the fixed-lease rules they describe the obligations
and the termination rights of the party whose tax is at issue. -/
inductive Transfer where
 | foreignCar (order : ExportedCar)
 | outsideContract (valid6067 incorporationIntoOutsideRealtyOnContract prescribedCertificate : Bool)
 | viaExporter (solelyOutside qualifiedAgent deliveryToOutsideContinentalPortBeforeUse : Bool)
 | shipped (order : Outbound)
 | oldLease (lessee : Bool) (lease : FixedLease)
 | federalProperty (fromUnincorporatedAgency reportedSurplus contractorInventory : Bool)
 | classes (safety : Bool) (chapter : Chapter)
 | ladenTrailer (newOrUsedTrailerOrSemi ladenConformingOneTrip4003_5 : Bool)
 | railroad (qualifyingRailEquipment carrierInCommerceOrItsLessor
      statutoryWorkOutside componentOrRelatedLaborServices : Bool)
 deriving Repr,ToJson,FromJson

def transferTerms : Transfer → Terms
 | .foreignCar x => claim "6366.2" (x.newCar && x.foreignResidentArrangedWithForeignAuthorizedDealerBeforeArrival)
                       (!x.inTransit6700_1 || !x.retailerDroveOrShippedToNonUSBeforeExpiry)
 | .outsideContract permit work proof => claim "6386" (permit && work) (!proof) .exemptSale
 | .viaExporter outside agent delivered => claim "6387" (outside && agent) (!delivered) .exemptSale
 | .shipped x => claim "6396" x.requiredBySaleContract (!interstate x) .exemptSale
 | .oldLease lessee x =>
   if lessee then claim "6407" (protectedPeriod x) false .exemptUse
   else claim "6391" (protectedPeriod x) x.lessorElectedTaxOnRent .exemptSale
 | .federalProperty fromAgency surplus stock => claim "6402" fromAgency (surplus || stock) .exemptUse
 | .classes safety c =>
   if safety then claim "6409" (materials c) (!c.nationalAndBoughtOrSoldMaterialsOrInsigniaRoutinelyWithSafetyClasses) .exemptUse
   else claim "6408" (materials c) (!c.purchasedMedicalLiterature) .exemptUse
 | .ladenTrailer trailer permit => claim "6410" trailer (!permit) .exemptUse
 | .railroad car carrier elsewhere charge => claim "6411" (car && carrier && charge) (!elsewhere) .exemptUse

def interstateEffect (k : String) (x : Transfer) := byNumber k (transferTerms x).classify

theorem side_of_transaction (k : String) (x : Transfer) (v : Effect) :
 interstateEffect k x=some v ↔ entitlement (transferTerms x) k v := authorized_effect ..

theorem export_shipment (x : Outbound) :
 interstateEffect "6396" (.shipped x)=some .exemptSale ↔
   x.requiredBySaleContract ∧ x.shippedOutsideInFact ∧ x.retailerTransportOrDeliveredToCarrierBrokerOrForwarder := by
 rw [side_of_transaction]
 simp [entitlement,transferTerms,claim,interstate];grind

theorem one_lease_two_parties (f : FixedLease) :
 (interstateEffect "6391" (.oldLease false f)=some .exemptSale ↔
   protectedPeriod f ∧ ¬f.lessorElectedTaxOnRent) ∧
 (interstateEffect "6407" (.oldLease true f)=some .exemptUse ↔ protectedPeriod f) := by
 simp [side_of_transaction,entitlement,transferTerms,claim]

def preexistingRental : FixedLease := ⟨⟨1965,7,31⟩,false,true⟩
end TaxLaw.SaleExemptionsLaw
