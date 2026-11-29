import TaxLaw.ContractsMeeting7702
namespace TaxLaw.DefinitionLaw
open Lean
abbrev Band := Nat × Nat × Nat × Nat
def corridorTable : List Band :=
 [(0,40,250,250),(40,45,250,215),(45,50,215,185),(50,55,185,150),
 (55,60,150,130),(60,65,130,120),(65,70,120,115),(70,75,115,105),
 (75,90,105,105),(90,95,105,100)]
def printBand (b : Band) :=
 s!"{b.1} {b.2.1} {b.2.2.1} {b.2.2.2}"
def corridorRow :=
 "In the case of an insured with an attained age as of the beginning of the contract year of: " ++
 "The applicable percentage shall decrease by a ratable portion for each full year: " ++
 "More than: But not more than: From: To: " ++ String.intercalate " " (corridorTable.map printBand) ++ "."
def interpolates (y v : Nat) (band : Band) :=
 let (lo,hi,initial,final):=band
 lo<y ∧ y≤hi ∧ (hi-lo)*v+(y-lo)*(initial-final)=(hi-lo)*initial
def asPrinted (y : Nat) :=
 if 0<y ∧ y≤95 then some (Conform.corridor y) else none
set_option maxHeartbeats 3200000 in
theorem ratable_per_full_year (y v : Nat) :
 asPrinted y=some v ↔ ∃ b∈corridorTable,interpolates y v b := by
 simp only [corridorTable,List.mem_cons,List.not_mem_nil,or_false,
      or_and_right,exists_or,exists_eq_left,interpolates]
 unfold asPrinted Conform.corridor;grind (splits := 20)
end TaxLaw.DefinitionLaw
