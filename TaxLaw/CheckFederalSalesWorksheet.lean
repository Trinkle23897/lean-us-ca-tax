import TaxLaw.StatutoryCheck
import TaxLaw.OptionalReport

namespace TaxLaw.CheckFederalSalesWorksheet
open Lean StatutoryCheck

open OptionalSales

-- One line 3 rate for each place. When a California locality
-- changed its rate during the year, use the number of days each
-- rate was in effect. The common extra denominator preserves the
-- weighted rate exactly. Other sites use the documented annual
-- local rate, after any adjustment instructed on line 3.
def annualRate (income size : Nat) (site : Place) : Option Rate := do
  let base ← priced site ⟨2025,1,1⟩ income size
  if site.state != .CA then return base
  let qs ← year income size site []
  let daily := (qs.map (fun p => p.weight*p.quote.extraPPM)).sum
  return {base with extraPPM := daily,divisorPPM := 365*base.divisorPPM}

def travel (income size : Nat) (first : Place) (changes : List Move) : Option (List Part) := do
  let places ← stops 0 first changes
  places.mapM fun h => do
    let q ← annualRate income size h.place
    return ⟨⟨2025,1,1⟩,days h,q⟩

def visitsTo (all : List Part) (p : Part) := all.filter (fun q => p.quote.state == q.quote.state)

-- Worksheet line 1 is already prorated for residence in each
-- state. With no local table and differing rates in that state,
-- line 3 uses locality days / 365. Line 6 multiplies the line 5
-- ratio by the first worksheet's line 1 for that state.
def separateSheets (all : List Part) (p : Part) :=
  p.quote.localTable.isNone && (visitsTo all p).any (fun q => q.quote.extraPPM != p.quote.extraPPM)

def localBasis (all : List Part) (p : Part) : Part :=
  if !separateSheets all p then p else
    {p with quote := {p.quote with
      localBasis := line1 (visitsTo all p),divisorPPM := p.quote.divisorPPM*365}}

def worksheets (all : List Part) := all.map (localBasis all)

def localDollars (all : List Part) (p : Part) : Rat :=
  let rate := p.quote.extraPPM*p.weight
  let divisor := 365*p.quote.divisorPPM
  if separateSheets all p then
    ((line1 (visitsTo all p)*rate : Nat) : Rat) / (365*divisor : Nat)
  else ((p.quote.localBasis*rate : Nat) : Rat)/divisor

theorem charge_once (all : List Part) :
    line1 (worksheets all) = line1 all ∧ line6 (worksheets all) = (all.map (localDollars all)).sum := by
  have state (p : Part) : (localBasis all p).quote.annual * (localBasis all p).weight =
      p.quote.annual * p.weight := by unfold localBasis; split <;> rfl
  have loc (p : Part) :
      (((localBasis all p).weight*(localBasis all p).quote.localBasis*(localBasis all p).quote.extraPPM : Nat) : Rat) /
        (365*(localBasis all p).quote.divisorPPM : Nat) = localDollars all p := by
    cases h : separateSheets all p <;>
      simp only [localBasis,localDollars,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,
        Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  simp only [line1,line6,worksheets,List.map_map,Function.comp_def,state,loc,and_self]

def totalDue (ps : List Part) (lineSevenCents : Nat) : Rat :=
  let y := (line1 ps : Rat)/365 + (ps.map (localDollars ps)).sum
  Rat.normalize ((lineSevenCents:Int)*y.den+100*y.num) (100*y.den) (by have := y.den_pos; omega)

theorem every_worksheet (ps : List Part) (extra : Nat) :
    totalSales (worksheets ps) extra = totalDue ps extra := by
  simp only [totalSales,stateAndLocal,totalDue,(charge_once ps).1,(charge_once ps).2]

def threePlaces : List Part :=
  [⟨⟨2025,1,1⟩,73,⟨.NV,685,none,685,10000,68500⟩⟩,
   ⟨⟨2025,1,1⟩,73,⟨.NV,685,none,685,20000,68500⟩⟩,
   ⟨⟨2025,1,1⟩,219,⟨.DE,0,none,0,0,10000⟩⟩]

-- A $274 state deduction, $8 and $16 district deductions,
-- and one $90 specified purchase.
theorem prorated_state_and_two_localities :
    finalDollars (totalSales (worksheets threePlaces) 9000) = 388 := by decide +kernel

end TaxLaw.CheckFederalSalesWorksheet
