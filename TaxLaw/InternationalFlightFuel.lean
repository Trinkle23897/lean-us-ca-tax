import TaxLaw.BulkBullionTransaction
namespace TaxLaw.SaleExemptionsLaw
open Lean
/-! One documented lot under §6357.5. A separate agency determination
governs revocation and any §6701 security required. -/
open California

structure AirDelivery where
 federalSuppliesExemption1309StillOperative : Bool
 date : Date
 airCommonCarrier : Bool
 fuelOrPetroleumProduct : Bool
 forItsCommonCarrierBusiness : Bool
 directlyIntoAircraftForConsumptionOrShipment : Bool
 purchaserOrThirdPartyStorage : Bool
 finalDestinationOutsideUS : Bool
 claimsExemption : Bool
 substantiallyPrescribedWritingStatesQuantity : Bool
 validPermitOrFuelNumberOnCertificate : Bool
 sellerAcceptsInGoodFaith : Bool
 sellerPermitRequiredOfCarrier : Bool
 boardNotifiedToFile : Bool
 boardRequestedRecords : Bool
 failedToProduceRequestedRecords : Bool
 firstDiversionOrFailureToDocumentInternationalUse : Option Date
 priceCentsOfLot : Nat
 deriving Repr, ToJson, FromJson

def airClaim (x : AirDelivery) :=
 x.federalSuppliesExemption1309StillOperative && x.fuelOrPetroleumProduct && x.airCommonCarrier && x.claimsExemption

def airPaper (x : AirDelivery) :=
 x.substantiallyPrescribedWritingStatesQuantity && x.validPermitOrFuelNumberOnCertificate

def flightLot (x : AirDelivery) : Products.Fuel :=
 ⟨airClaim x,x.forItsCommonCarrierBusiness && x.directlyIntoAircraftForConsumptionOrShipment &&
    !x.purchaserOrThirdPartyStorage,x.finalDestinationOutsideUS,airPaper x,x.priceCentsOfLot,
    x.firstDiversionOrFailureToDocumentInternationalUse.isSome⟩

structure CarrierDuties where
 purchaseExempt : Bool
 sellerRelieved : Bool
 fuelNumberRequiredAndBoardMayRequireSecurity : Bool
 boardPrescribedReturnsRequired : Bool
 recordsDue : Bool
 boardMayRevokeFuelNumber : Bool
 eventOfDeemedRetailSale : Option Nat
 deemedGrossReceipts : Nat
 deriving Repr, ToJson, DecidableEq

def airlineAssessment (x : AirDelivery) : CarrierDuties :=
 let lot := flightLot x
 let register := airClaim x && !x.sellerPermitRequiredOfCarrier
 let records := airClaim x && x.boardRequestedRecords
 let back := airClaim x && lot.divertedOrUndocumented
 ⟨Products.purchaseFuel lot,airClaim x && airPaper x && x.sellerAcceptsInGoodFaith,
   register,register && (x.boardNotifiedToFile || back),records,
   records && x.failedToProduceRequestedRecords,
   if back then x.firstDiversionOrFailureToDocumentInternationalUse.map Date.stamp else none,
   if back then x.priceCentsOfLot else 0⟩

def validFlight (x : AirDelivery) :=
 x.date.valid && x.firstDiversionOrFailureToDocumentInternationalUse.all (fun d=> d.valid && d.stamp ≥ x.date.stamp)

def flightResult (x : AirDelivery) :=
 if validFlight x then some (airlineAssessment x) else none

theorem international_purchase (x : AirDelivery) (r : CarrierDuties) :
 flightResult x=some r ↔ validFlight x ∧
   (r.purchaseExempt ↔ airClaim x ∧ x.forItsCommonCarrierBusiness ∧
      x.directlyIntoAircraftForConsumptionOrShipment ∧ ¬x.purchaserOrThirdPartyStorage ∧
      x.finalDestinationOutsideUS ∧ airPaper x) ∧
   (r.sellerRelieved ↔ airClaim x ∧ airPaper x ∧ x.sellerAcceptsInGoodFaith) ∧
   (r.fuelNumberRequiredAndBoardMayRequireSecurity ↔ airClaim x ∧ ¬x.sellerPermitRequiredOfCarrier) ∧
   (r.boardPrescribedReturnsRequired ↔ r.fuelNumberRequiredAndBoardMayRequireSecurity ∧
        (x.boardNotifiedToFile ∨ r.eventOfDeemedRetailSale.isSome)) ∧
   (r.recordsDue ↔ airClaim x ∧ x.boardRequestedRecords) ∧
   (r.boardMayRevokeFuelNumber ↔ r.recordsDue ∧ x.failedToProduceRequestedRecords) ∧
   r.eventOfDeemedRetailSale =
      (if airClaim x then x.firstDiversionOrFailureToDocumentInternationalUse.map Date.stamp else none) ∧
   r.deemedGrossReceipts=(if r.eventOfDeemedRetailSale.isSome then x.priceCentsOfLot else 0) := by
 have same (b c : Bool) : (b=c) ↔ (b=true ↔ c=true) := by cases b <;> cases c <;> decide
 cases r
 cases f : x.firstDiversionOrFailureToDocumentInternationalUse <;> cases a : airClaim x <;>
   simp [flightResult,airlineAssessment,Products.purchaseFuel,flightLot,f,a] <;> grind (splits := 19)

def refuelPlane (domesticUseLater : Bool) : AirDelivery :=
 ⟨true,⟨2025,5,1⟩,true,true,true,true,false,true,true,true,true,true,false,false,true,false,
   if domesticUseLater then some ⟨2025,5,3⟩ else none,1000000⟩
end TaxLaw.SaleExemptionsLaw
