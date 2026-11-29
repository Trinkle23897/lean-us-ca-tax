import TaxLaw.OutOfStateLenders
namespace TaxLaw.ConstructionLaw
open Lean
open California (Date)
open California.Construction (specifiedDate)
structure Row where
 label : String
 beginYear : Nat
 throughYear : Option Nat
 ircYear : Nat
 january : Nat
 deriving Repr,DecidableEq
def dateRow (r : Row) : Date := ⟨r.ircYear,1,r.january⟩
def calendar : List Row :=
 [⟨"A",1983,some 1983,1983,15⟩,
  ⟨"B",1984,some 1984,1984,1⟩,
  ⟨"C",1985,some 1985,1985,1⟩,
  ⟨"D",1986,some 1986,1986,1⟩,
  ⟨"E",1987,some 1988,1987,1⟩,
  ⟨"F",1989,some 1989,1989,1⟩,
  ⟨"G",1990,some 1990,1990,1⟩,
  ⟨"H",1991,some 1991,1991,1⟩,
  ⟨"I",1992,some 1992,1992,1⟩,
  ⟨"J",1993,some 1996,1993,1⟩,
  ⟨"K",1997,some 1997,1997,1⟩,
  ⟨"L",1998,some 2001,1998,1⟩,
  ⟨"M",2002,some 2004,2001,1⟩,
  ⟨"N",2005,some 2009,2005,1⟩,
  ⟨"O",2010,some 2014,2009,1⟩,
  ⟨"P",2015,some 2024,2015,1⟩,
  ⟨"Q",2025,none,2025,1⟩]

/-- Reconstruct the complete table in the normalized CAML body.
    The last two rows have fewer explicit cell breaks. -/
def printRow (r : Row) : String :=
 let interval := match r.throughYear with
 | none => " January 1, " ++ toString r.beginYear
 | some z => " | January 1, " ++ toString r.beginYear ++ ", and on or before December" ++
     (if r.label == "P" then " " else " | ") ++ "31, " ++ toString z
 " (" ++ r.label ++ ") For taxable years beginning on or after" ++ interval ++
    " | January " ++ toString r.january ++ ", " ++ toString r.ircYear
def wholeTable := "Taxable Year | Specified Date of Internal Revenue Code Sections" ++
  String.join (calendar.map printRow)
def datesAt (y : Nat) : List Date :=
  (calendar.filter (fun r => r.beginYear ≤ y && r.throughYear.all (y ≤ ·))).map dateRow
def endpoint (y : Nat) := min 2025 (max y 1982)
theorem asAtEndpoint (y : Nat) :
 datesAt y = datesAt (endpoint y) ∧ specifiedDate y=specifiedDate (endpoint y) := by
  have bounds : calendar.all (fun r => 1983≤r.beginYear && r.beginYear≤2025 &&
      r.throughYear.all (·<2025)) = true := by decide +kernel
  constructor
  · unfold datesAt
    congr 1
    apply List.filter_congr
    intro r hr
    have fits := List.all_eq_true.mp bounds r hr
    cases e:r.throughYear <;> simp [e,endpoint] at * <;>grind
  · by_cases early : y<1983
    · have cl : endpoint y=1982 := by unfold endpoint;omega
      simp [specifiedDate,early,cl]
    by_cases recent : y≥2025
    · have cl : endpoint y=2025 := by unfold endpoint;omega
      simp [specifiedDate,early,recent,cl,show y≠1983 by omega]
    have cl : endpoint y=y := by unfold endpoint;omega
    rw [cl]
set_option maxRecDepth 10000
theorem table_matches_all (y : Nat) :
    datesAt y=(specifiedDate y).toList := by
  have verified : (List.range 44).all (fun i =>
     datesAt (1982+i) == (specifiedDate (1982+i)).toList) := by decide +kernel
  rw [(asAtEndpoint y).1,(asAtEndpoint y).2]
  have k := List.all_eq_true.mp verified (endpoint y-1982)
        (by simp [List.mem_range,endpoint];omega)
  have e : 1982 + (endpoint y - 1982) = endpoint y := by unfold endpoint;omega
  simpa [e] using k

theorem one_cutoff (y : Nat) (d : Date) :
 specifiedDate y=some d ↔ datesAt y=[d] := by
  rw [table_matches_all]; cases specifiedDate y <;>simp
theorem every_listed_year (y : Nat) :
  (datesAt y).length = if y<1983 then 0 else 1 := by
  rw [table_matches_all]
  by_cases e:y<1983 <;>simp [specifiedDate,e]
  split <;>rfl
end TaxLaw.ConstructionLaw
