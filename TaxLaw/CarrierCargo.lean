import TaxLaw.FleetDelivery
namespace TaxLaw.Shops
open SourceReading Lean
inductive Carrier where
  | commonNonFuel (viaOwnWithBillToOutside : Bool)
  | foreignAirNonAircraftFuelAndNonPetroleum (viaOwnToForeign : Bool)
  | waterFuel (immediateDirectToShipNoStorage : Bool) (afterFirstDestinationPriceCents : Nat)
  deriving Repr, ToJson, FromJson
structure Cargo where
  carrier : Carrier
  priceCents : Nat
  prescribedCertificateWithQuantityIfRequired : Bool
  validSalesPermit : Bool
  registeredForFuel : Bool
  goodFaithAcceptance : Bool
  documentedAndCarrierBusinessOnly : Bool
  deriving Repr, ToJson, FromJson
def water : Carrier → Bool
  | .waterFuel .. => true
  | _ => false
def offered (p : Cargo) (later : Bool) : Nat :=
  match p.carrier with
  | .commonNonFuel true => p.priceCents
  | .foreignAirNonAircraftFuelAndNonPetroleum true =>
    if p.prescribedCertificateWithQuantityIfRequired then p.priceCents else 0
  | .waterFuel true price =>
    if !later && p.prescribedCertificateWithQuantityIfRequired &&
        (p.validSalesPermit || p.registeredForFuel)
    then min price p.priceCents else 0
  | _ => 0
structure CargoBase where
  initialSellerBaseCents : Nat
  exemptIfSubstantiatedCents : Nat
  carrierTreatedAsRetailerCents : Nat
  sellerCertificateProtection : Bool
  needsFuelRegistrationForClaim : Bool
  permitMayRequireSecurity : Bool
  deriving DecidableEq, Repr, ToJson
def shipment (p : Cargo) (later : Bool) : CargoBase :=
  let n := offered p later
  let register := !later && water p.carrier && !p.validSalesPermit
  let certificate := match p.carrier with | .commonNonFuel _ => false | _ => true
  ⟨p.priceCents-n,n,if p.documentedAndCarrierBusinessOnly then 0 else n,
   n > 0 && certificate && p.goodFaithAcceptance,register,register⟩
def boarding (later : Bool) :=
  direct (fun x : Date × Cargo => x.1.valid && decide (x.1.year ≥ 2029) == later)
    (fun x => shipment x.2 later)
def waterNow : Article "CA:6385" := ⟨boarding false⟩
def waterLater : Article "CA:6385" := ⟨boarding true⟩
theorem fuel_sunset (p : Cargo) (n : Nat) (directDelivery : Bool)
    (h : p.carrier = .waterFuel directDelivery n) :
    (shipment p true).initialSellerBaseCents = p.priceCents := by
  cases directDelivery <;> simp [shipment,offered,h]
structure FuelCertificate where
  validRefundCertificate : Bool
  goodFaith : Bool
  eligibleUseAndReceivedCreditOrRefund : Bool
  taxOnExciseCents : Nat
  coveredByRemittanceCents : Nat
  knowsIneligibleAtPurchase : Bool
  personalGainOrTaxAvoidance : Bool
  toEvadePaymentToSeller : Bool
def extraCharge (s : FuelCertificate) :=
  if s.knowsIneligibleAtPurchase && (s.personalGainOrTaxAvoidance || s.toEvadePaymentToSeller)
  then max 50000 ((s.taxOnExciseCents+5)/10) else 0
def fuelRelief : Article "CA:6423" :=
  ⟨direct FuelCertificate.validRefundCertificate (fun q =>
       (q.goodFaith,if q.eligibleUseAndReceivedCreditOrRefund then 0
          else q.taxOnExciseCents-q.coveredByRemittanceCents,
        if q.knowsIneligibleAtPurchase then q.taxOnExciseCents else 0,
        extraCharge q,q.toEvadePaymentToSeller && q.knowsIneligibleAtPurchase))⟩
def useInstead : Article "CA:6421" :=
  ⟨direct (fun p : Bool × Bool × Movement × Nat => p.1)
    (fun (_,acceptedInGoodFaith,differentUse,cost) =>
      (acceptedInGoodFaith,if actualUse {differentUse with
        transportedForSoleUseOutsideOrIncorporatedAndSent := false} false
        then some (differentUse.day,cost) else none))⟩
def reportShip (q : Cargo) : Except String CargoBase := do
  if let .waterFuel _ n := q.carrier then
    if n > q.priceCents then throw "Claimed consumption exceeds total price."
  return shipment q false
def vessel (proof : Bool) : Cargo := ⟨.waterFuel true 7300000,10000000,true,false,true,true,proof⟩
end TaxLaw.Shops
