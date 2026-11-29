import TaxLaw.WageAndLandCarry
namespace TaxLaw.ConstructionLaw
open Lean
def group25 (company later : Bool) : Election3870 :=
 let basic := (Conform.combinedClaim true 2028).unit
 let recipient := authorizedFor company
 ⟨⟨{basic with year := if later then 2029 else 2025}, .noWaiverInAnnualBudget⟩,
  [⟨1,recipient,4500000,500000,0,400000,true⟩,⟨2,recipient,3000000,0,1000000,600000,true⟩],true,true⟩
def single25 (later : Bool) : Election3870 :=
 let x := petition false (makeCarry true) 6600000 6130135 0
 {x with tested:={x.tested with unit:={x.tested.unit with year:=if later then 2027 else 2025}}}
def electedUnit (later company : Bool) := if company then group25 company later else single25 later
def beginPayment (later company : Bool) : PaidAfter :=
 let p := electedUnit later company
 ⟨p,1,3,⟨p.tested.unit.year+3,1,1⟩,40000,10000,true⟩
def numberUnder (k : CapVersion) : Nat :=
 match k with
 | .half => 2009
 | .recovery => 2021
 | .chapter42 => 2025
 | .chapter344 => 2027
 | .after2029 => 2030
def oneBeforeGroup (k : CapVersion) : Aggregate :=
  let p := (alone 10000001 10000001 800)
  ⟨{p.unit with year:=numberUnder k,incomeThen:=500000},p.budget⟩
def itemBefore (k : CapVersion) (company : Bool) : Item :=
 ⟨numberUnder k, if company then "23610.5" else "17058",true,.tax⟩
def filmHeld (later : Bool) : FilmPayment :=
 ⟨true,true,440,1000,550,20,some 2027,2027, some (if later then 2026 else 2025)⟩
def adjustedTax (later : Bool) : Revised :=
 ⟨if later then 2028 else 2025,.netTaxChanged,100000,60001,39999⟩
end TaxLaw.ConstructionLaw
