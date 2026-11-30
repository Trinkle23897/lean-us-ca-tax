import TaxLaw.TaxableRemainder
import TaxLaw.TravelUse
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Shops California

/-! Exactly two entries by the same individual, ordered, with
no earlier imports consuming the available allowance. No table
election. The tax applied to the bases uses the ordinary use
tax and the common Form 540 worksheet. -/
def personalImports (x : TwoTrips) :=
 x.samePersonAllImportsNoPriorPersonalGoodsActualMethodNoOtherPayment &&
 x.first.on.valid && x.next.on.valid && x.first.on.stamp≤x.next.on.stamp

def sharesAllowance (x : TwoTrips) :=
 x.first.handCarriedPersonally && x.next.handCarriedPersonally && within30 x.first x.next

def tripBases (x : TwoTrips) :=
 if personalImports x then some (travelBase x.first 0,travelBase x.next (previous x.first x.next))
 else none

def initialImport (e : Entry) :=
 if e.handCarriedPersonally then e.foreignRetailCents-80000 else e.foreignRetailCents

def importsTotal (x : TwoTrips) :=
 if sharesAllowance x then x.first.foreignRetailCents+x.next.foreignRetailCents-80000
 else initialImport x.first+initialImport x.next

theorem customs_window (x : TwoTrips) (v : Nat × Nat) :
 tripBases x=some v ↔ personalImports x ∧
 v.1=initialImport x.first ∧ v.1+v.2=importsTotal x := by
 cases v
 cases f : x.first.handCarriedPersonally <;> cases n : x.next.handCarriedPersonally <;>
 cases t : within30 x.first x.next <;>
 simp [tripBases,travelBase,previous,initialImport,importsTotal,sharesAllowance,
       Sales.qualifiedHandCarriedBase,f,n,t] <;> grind

def line91Carry (x : TwoTrips) :=
 (travelBill x).toOption.map fun r => (r.first.baseCents+r.next.baseCents,r.useLine91)

def importsAtRate (lastDay : Nat) (carried : Bool) :=
 {bring lastDay carried with usedAt:=.verifiedAllIn 97500}

theorem august_purchase_base :
 tripBases (importsAtRate 30 true)=some (0,110000) ∧
 tripBases (importsAtRate 31 true)=some (0,40000) ∧
 tripBases (importsAtRate 31 false)=some (0,120000) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem combined_use_returns :
 line91Carry (importsAtRate 30 true)=some (110000,107) ∧
 line91Carry (importsAtRate 31 true)=some (40000,39) ∧
 line91Carry (importsAtRate 31 false)=some (120000,117) := by decide +kernel
end TaxLaw.SaleExemptionsLaw
