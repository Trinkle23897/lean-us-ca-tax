import TaxLaw.SeparateDenominators
namespace TaxLaw.ExchangeGainLaw
open Lean
/-- FTB Pub. 1100 §F examples 16–18. One prior like-kind
    exchange. Full subsequent taxable sale. No losses, intervening
    conversions, non-US land, or further basis changes. An inbound
    nonresident's decline from the exchange value is reserved. -/
structure Sites where
 firstInCalifornia : Bool
 replacementHere : Bool
 residentAtSale : Bool
 deferred : Nat
 realizedAtSale : Nat
 deriving Repr,ToJson,FromJson
def supported (p : Sites) :=
 p.residentAtSale || p.firstInCalifornia || !p.replacementHere || p.deferred≤p.realizedAtSale
def oldGain (x : Sites) := min x.deferred x.realizedAtSale
def taxableGain (x : Sites) :=
 if x.residentAtSale then x.realizedAtSale else
   (if x.firstInCalifornia then oldGain x else 0) +
   (if x.replacementHere then x.realizedAtSale-oldGain x else 0)
def sourcedSale (p : Sites) := if supported p then some (taxableGain p) else none
def Allocation (p : Sites) (g : Nat) :=
 g≤p.realizedAtSale ∧
 (if p.residentAtSale then g=p.realizedAtSale
  else match p.firstInCalifornia,p.replacementHere with
   | true,true=>g=p.realizedAtSale
   | true,false=>g=min p.realizedAtSale p.deferred
   | false,true=>g+p.deferred=p.realizedAtSale
   | false,false=>g=0)
theorem two_places (x : Sites) (v : Nat) :
 sourcedSale x=some v ↔ Allocation x v := by
 rcases x with ⟨a,b,r,d,n⟩
 cases r <;>cases a <;>cases b <;>
   simp [sourcedSale,supported,taxableGain,oldGain,Allocation] <;>omega
theorem publication1100 :
 sourcedSale ⟨true,false,false,15000,20000⟩=some 15000 ∧
 sourcedSale ⟨false,true,false,10000,50000⟩=some 40000 ∧
 sourcedSale ⟨false,true,true,12000,40000⟩=some 40000 := by decide +kernel

/-- Example 16 also has a final disclosure even when the
    property's decline reduces the sourced amount. Example 18
    may call for an other-state tax credit, calculated separately. -/
def recordProperty (y : Sites) :=
 {stillOwn with
     initialFromCAtoOutsideWithDeferredUnder1031:=y.firstInCalifornia && !y.replacementHere,
     completelyRecognizedYear:=some 2025, failedInformationFiling:=false}
def lastReport (x : Sites) :=
 if x.firstInCalifornia && !x.replacementHere then Disposition.Form.finalStatement else .none
theorem close_statement (x : Sites) :
 report (recordProperty x)=some (lastReport x,false) := by
 cases a:x.firstInCalifornia <;>cases b:x.replacementHere <;>
   simp only [recordProperty,lastReport,a,b] <;> decide +kernel
end TaxLaw.ExchangeGainLaw
