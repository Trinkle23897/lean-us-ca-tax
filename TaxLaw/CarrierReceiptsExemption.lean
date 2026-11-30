import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products California
inductive FlightItem where
 | aircraft
 | portableGroundOperationOrIntegralComponent (transportOnly : Bool)
 | maintenance (incorporatedPartOrRelatedLabor faaCompliant : Bool)
 | soldToMakerForAircraftItWillLease (incorporated : Bool)
 deriving Repr,ToJson,FromJson

inductive Customer where
 | foreignGovernmentUsingOutside
 | nonresidentHereForRemovalOnly
 | commonCarrier (authorized regularlyTransportsForHire boardAcceptsRebuttal : Bool)
 | other
 deriving Repr,ToJson,FromJson

structure CarrierTransaction where
 date : Date
 aircraftSoldOrLeasedOn : Date
 supply : FlightItem
 user : Customer
 acquisitionCostCents : Nat
 annualCarrierReceiptsCents : Nat
 selfAndRelatedPartyReceiptsCents : Nat
 deriving Repr,ToJson,FromJson

def netCarrierSales (x : CarrierTransaction) :=
 x.annualCarrierReceiptsCents-x.selfAndRelatedPartyReceiptsCents

def presumedNotCommon (x : CarrierTransaction) :=
 x.aircraftSoldOrLeasedOn.stamp ≥ 19970101 &&
   5*netCarrierSales x ≤ x.acquisitionCostCents && netCarrierSales x ≤ 5000000

theorem lesser_receipts (x : CarrierTransaction) :
 presumedNotCommon x ↔ x.aircraftSoldOrLeasedOn.stamp≥19970101 ∧
    netCarrierSales x ≤ min (x.acquisitionCostCents / 5) 5000000 := by
 simp [presumedNotCommon];omega

def station : FlightItem → Bool
 | .portableGroundOperationOrIntegralComponent _ => true
 | _ => false

def aircraftCharge (lease : Bool) (x : CarrierTransaction) :=
 match x.supply with
 | .aircraft => true
 | .portableGroundOperationOrIntegralComponent soleTransport => !lease && !soleTransport
 | .maintenance included faa => !lease && 19961001 ≤ x.date.stamp && included && faa
 | .soldToMakerForAircraftItWillLease builtIn => lease && builtIn

def exemptFlying (x : CarrierTransaction) :=
 match x.user with
 | .commonCarrier authorized commercial evidence =>
     authorized && commercial && !station x.supply && (!presumedNotCommon x || evidence)
 | .other => false
 | _ => true

def airlineBooks (x : CarrierTransaction) :=
 x.date.valid && x.aircraftSoldOrLeasedOn.valid &&
 x.selfAndRelatedPartyReceiptsCents ≤ x.annualCarrierReceiptsCents

def carrierGrant (lease : Bool) (x : CarrierTransaction) :=
 if airlineBooks x then some (aircraftCharge lease x && exemptFlying x) else none

def FlightUse (x : CarrierTransaction) : Customer → Prop
 | .commonCarrier a r evidence =>
   a ∧ r ∧ ¬station x.supply ∧ (presumedNotCommon x → evidence)
 | .other => False
 | _ => True

theorem aircraft_qualification (lease : Bool) (x : CarrierTransaction) (b : Bool) :
 carrierGrant lease x=some b ↔ airlineBooks x ∧
    (b ↔ aircraftCharge lease x ∧ FlightUse x x.user) := by
 cases who : x.user <;> simp [carrierGrant,exemptFlying,FlightUse,who] <;> grind

def atFiftyThousand (rebut : Bool) : CarrierTransaction :=
 ⟨⟨2025,5,2⟩,⟨2025,5,2⟩,.aircraft,.commonCarrier true true rebut,30000000,8500000,3500000⟩

theorem airborne_threshold :
 carrierGrant false (atFiftyThousand false)=some false ∧
 carrierGrant false (atFiftyThousand true)=some true ∧
 carrierGrant true {atFiftyThousand false with annualCarrierReceiptsCents:=8500001}=some true := by
 decide +kernel
end TaxLaw.SaleExemptionsLaw
