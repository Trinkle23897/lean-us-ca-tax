import TaxLaw.CountyLossYears
namespace TaxLaw.DamageLaw
open Lean
open Loss
def exampleEvent (n : Nat) : Event :=
 let (d,k,county):California.Date × Cause × String :=
    match n with
    | 4=>(⟨1987,10,1⟩,.quake,"Los Angeles")
    | 44=>(⟨2010,1,9⟩,.quake,"Humboldt")
    | 45=>(⟨2010,4,4⟩,.quake,"Imperial")
    | 48=>(⟨2010,1,20⟩,.storm,"San Francisco")
    | 50=>(⟨2011,3,11⟩,.tsunami,"Mendocino")
    | 51=>(⟨2010,9,9⟩,.explosionAndFire,"San Mateo")
    | 52=>(⟨2011,3,23⟩,.storm,"Santa Cruz")
    | 53=>(⟨2011,11,30⟩,.wind,"San Bernardino")
    | 54=>(⟨2014,5,14⟩,.wildfire,"San Diego")
    | _=>(⟨1987,9,1⟩,.quake,"Los Angeles")
 ⟨d,d.year,k,county,"",true,true,n<52⟩
def countyHistory (n : Nat) (company prior : Bool) : ReliefCheck :=
 let e:=exampleEvent n
 let c:DisasterClaim:=⟨company,e,n,200000,prior,true,false,25000,25000,false,true⟩
 ⟨c,List.replicate (2024-(award c (electBack c)).deductionYear) 10000⟩
-- Despite otherwise parallel enumerations, the company rule
-- restricts paragraphs (4) and (5) to October earthquakes.
theorem different_quake_month (e : Event) (k : e.cause=.quake)
 (y : e.eventDate.year=1987 ∨ e.eventDate.year=1989)
 (r : e.inCalifornia) (z : e.governorDisasterArea)
 (ok : e.eventDate.valid) (p : e.namedEventRelatednessProclamationsVerified) :
 let n:=if e.eventDate.year=1987 then 4 else 5
 n∈eventsAt ⟨false,1,43⟩ e ∧
 (n∈eventsAt ⟨true,1,43⟩ e ↔ e.eventDate.month=10) := by
 have t (c : Bool):=(include_each_cause ⟨c,1,43⟩ e _).mp rfl |>.2
 rcases y with y|y <;>simp [t,k,y,ok,r,z,p,listed] <;>omega
theorem two_windows (s : Range) (x : ReliefCheck) (v : Relief)
 (h : chooseOld s x=some (some v)) :
 let first:=v.original.deductionYear
 let excess:=v.original.separateExcess
 let used:=x.amountsEarlierInOrder
 (v.original.includedInOrdinaryComputation>0 → excess=0) ∧
 v.separateBefore2025Use=
 if first+5≥2025 then excess-used.sum
 else if first+15≥2025 then reduction (excess-(used.take 5).sum) first - (used.drop 5).sum
 else 0 := by
 have q:=(section_of_origin _ _ _).mp h
 have f:EndBalance x v:=by grind
 have k:=disaster_partition x.claim (electBack x.claim)
 simp only [EndBalance,legacyAvailable] at f;grind
end TaxLaw.DamageLaw
