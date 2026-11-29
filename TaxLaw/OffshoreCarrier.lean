import TaxLaw.ResidentialUnit
import TaxLaw.CarrierCargo
namespace TaxLaw.GoodsLaw
open Lean
open Shops (Cargo CargoBase)
open California (Date)
def CertifiedPortion (future : Bool) (q : Cargo) : Nat → Prop :=
  fun n => match q.carrier with
  | .commonNonFuel deliver =>
     if deliver then n=q.priceCents else n=0
  | .foreignAirNonAircraftFuelAndNonPetroleum deliver =>
     if deliver ∧ q.prescribedCertificateWithQuantityIfRequired then n=q.priceCents else n=0
  | .waterFuel direct v =>
     if ¬future ∧ direct ∧ q.prescribedCertificateWithQuantityIfRequired ∧
       (q.validSalesPermit ∨ q.registeredForFuel) then n = min q.priceCents v else n = 0
theorem eligible_cargo (future : Bool) (q : Cargo) (n : Nat) :
    Shops.offered q future = n ↔ CertifiedPortion future q n := by
   cases c : q.carrier with
   | commonNonFuel d | foreignAirNonAircraftFuelAndNonPetroleum d | waterFuel d _ =>
      cases d <;> simp [c,CertifiedPortion,Shops.offered] <;> grind
def shipmentFor (e : Date × Cargo) := Shops.shipment e.2 (decide (e.1.year ≥ 2029))
def applicableCargo (future : Option Bool) (e : Date × Cargo) :=
   e.1.valid && 2025 ≤ e.1.year && future.all (· == decide (e.1.year ≥ 2029)) &&
    (match e.2.carrier with | .waterFuel _ v => decide (v ≤ e.2.priceCents) | _ => true)
def cargoAmount (f : Option Bool) (e : Date × Cargo) : Option CargoBase :=
   if applicableCargo f e then some (shipmentFor e) else none
def HasCertificate : Shops.Carrier → Bool | .commonNonFuel _ => false | _ => true
def CargoRule (q : Cargo) (year : Nat) (r : CargoBase) :=
   CertifiedPortion (decide (year ≥ 2029)) q r.exemptIfSubstantiatedCents ∧
   r.initialSellerBaseCents+r.exemptIfSubstantiatedCents=q.priceCents ∧
   (r.carrierTreatedAsRetailerCents=if q.documentedAndCarrierBusinessOnly then 0
      else r.exemptIfSubstantiatedCents) ∧
   Identifies (0 < r.exemptIfSubstantiatedCents ∧ HasCertificate q.carrier ∧ q.goodFaithAcceptance)
                r.sellerCertificateProtection ∧
   Identifies (year < 2029 ∧ Shops.water q.carrier ∧ ¬q.validSalesPermit)
               r.needsFuelRegistrationForClaim ∧ r.permitMayRequireSecurity = r.needsFuelRegistrationForClaim
theorem claimant_and_disqualification (f : Option Bool) (e : Date × Cargo) (v : CargoBase) :
    cargoAmount f e = some v ↔ applicableCargo f e ∧ CargoRule e.2 e.1.year v := by
   have b : Shops.offered e.2 (decide (e.1.year ≥ 2029)) ≤ e.2.priceCents := by
       unfold Shops.offered; split <;> grind
   cases v
   cases c : e.2.carrier <;> simp [cargoAmount,CargoRule,shipmentFor,Shops.shipment,c,
       HasCertificate,←eligible_cargo,Identifies] <;> grind
theorem survives_price_rules (k : Bool) (x : Date × Cargo)
    (v : CargoBase) (e : cargoAmount (some k) x = some v) :
     cargoAmount none x = some v := by
   unfold cargoAmount applicableCargo at *;simp at *;grind
end TaxLaw.GoodsLaw
