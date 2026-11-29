import TaxLaw.TransitBonds
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
structure BusLine where
 day : Date
 pucPassengerStage : Bool
 localExclusive : Bool
 compensation : Bool
 charter : Bool
 oneWayFeet : Nat
 lpgGallons : Nat
 noFlatOrOtherGround : Bool
 deriving Repr,FromJson,ToJson
structure BusBill where
 exemptFromOrdinary : Bool
 ordinaryCents : Nat
 replacementCents : Nat
 totalCents : Nat
 deriving Repr,DecidableEq,ToJson
def routeBill (x : BusLine) : BusBill :=
 let u := BusUse.passengerStage x.pucPassengerStage x.localExclusive x.compensation x.oneWayFeet
 match millsHayesCents x.charter u x.lpgGallons with
 | some cents => ⟨true,0,cents,cents⟩
 | none =>
   let amount := unitPrice 18 .lpg*x.lpgGallons/100
   ⟨false,amount,0,amount⟩
theorem no_double_bus (x : BusLine) :
 (routeBill x).ordinaryCents = 0 ∨ (routeBill x).replacementCents = 0 := by
 simp only [routeBill]
 split <;> simp
def lineCharge (x : BusLine) : Except String BusBill :=
 if x.day.valid2025 && x.noFlatOrOtherGround then .ok (routeBill x)
 else .error "Only otherwise taxable 2025 LPG use. Resolve flat fee and exemption grounds."
def localBus (extraFeet charter : Bool) : BusLine :=
 ⟨⟨2025,5,1⟩,true,true,true,charter,if extraFeet then 264001 else 264000,100,true⟩
end TaxLaw.FuelSale
