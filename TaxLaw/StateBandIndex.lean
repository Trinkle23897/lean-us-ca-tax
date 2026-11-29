import TaxLaw.AugustPrices
import TaxLaw.StateIncome
namespace TaxLaw.PriceIndex
open Lean
open TaxCode.Individual

structure StateNotice where
  firstJune : Nat
  secondJune : Nat
  dirTransmitAllItemsChangeBy : California.Date
  deriving Repr, ToJson, DecidableEq

def stateNotice (year : Nat) : Option StateNotice :=
  if year ≥ 1988 then some ⟨year-1,year,⟨year,8,1⟩⟩ else none

theorem annual_notice (y : Nat) :
    (stateNotice y = none ↔ y < 1988) ∧
    (1988 ≤ y → stateNotice y = some ⟨y-1,y,⟨y,8,1⟩⟩) := by
  unfold stateNotice; grind

theorem annual_state (year previous : Nat) (bp : Int) :
    let one := if year < 1988 then 1880 else
      ((previous * (10000+bp) + 5000)/10000).toNat
    Definitions.annualAmounts year previous bp = (one,2*one) := rfl

-- Round the indexed lower edges first. Use twice the rounded single
-- figure for joint filers. Accumulate the cents on each completed
-- band to reproduce the figures actually printed on the 540.
def previous (hoh : Bool) : List Nat :=
  if hoh then [21527,51000,65744,81364,96107,490493,588593,980987]
  else [10756,25499,40245,55866,70606,360659,432787,721314]

def edges (f : Filing) (bp : Int) : List Nat :=
  let scale := if f == .mfj || f == .qss then 2 else 1
  (previous (f == .hoh)).map fun t => scale * Definitions.indexCA t bp

def accumulate (row : California.Band) : List (Nat × Int) → List California.Band
  | [] => [row]
  | (edge,r)::rest =>
    let base := row.base + (((edge:Int)-row.lower)*row.rate + 5)/10
    row :: accumulate ⟨edge,base,r⟩ rest

def stateBands (f : Filing) : List California.Band :=
  (accumulate ⟨0,0,10⟩ ((edges f 300).zip [20,40,60,80,93,103,113,123])).reverse

theorem print_schedule (f : Filing) : stateBands f = California.bands f := by
  cases f <;> decide +kernel

theorem reaches540 (f : Filing) (taxable : Int) :
    California.schedule (stateBands f) (California.taxInput taxable) =
      California.regularTax f taxable := by rw [print_schedule]; rfl

-- Rounding only once would reduce the base at this edge by one cent.
theorem different_cents :
    (Taxable.marginal 1 (stateBands .single) 742953 + 5)/10 = 7221983 ∧
    ((stateBands .single)[0]?).map (·.base) = some 7221984 := by decide +kernel

theorem unindexed_extra (t : Int) :
    California.behavioralHealth t = California.percent (max 0 (t-1000000)) 1 := by
  simp [California.behavioralHealth, California.percent, California.nearest, California.pos]
end TaxLaw.PriceIndex
