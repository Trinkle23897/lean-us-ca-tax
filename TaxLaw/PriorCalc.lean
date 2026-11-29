import TaxLaw.Printed
import TaxLaw.StateBandIndex
import TaxLaw.FarmAveraging
namespace TaxLaw.Assess
open Lean
open TaxCode.Individual
open Printed (Line)
-- Prior returns used for a 2025 restoration. These are 2024 rates.
-- The 1040 table midpoint is represented in half-dollar units.
def priorPlace (state : Bool) (x : Int) :=
  if state then California.taxInput x else C.midpoint2 x
theorem ordered_place (state : Bool) {a b : Int} (h : a ≤ b) :
    priorPlace state a ≤ priorPlace state b := by
  cases state
  · change C.midpoint2 a ≤ C.midpoint2 b
    unfold C.midpoint2;repeat' split
    all_goals omega
  · exact California.input_monotone h

def bands24 (f : Filing) :=
  (PriceIndex.accumulate ⟨0,0,10⟩ ((PriceIndex.edges f 0).zip [20,40,60,80,93,103,113,123])).reverse
def steps24 (f : Filing) (doubled : Nat) :=
  let lower := match f with | .mfj | .qss => 23200 | .hoh => 16550 | _ => 11600
  let upper := match f with | .mfj | .qss => 94300 | .hoh => 63100 | _ => 47150
  10*doubled+2*(doubled-2*lower)+10*(doubled-2*upper)
private theorem two_first (l u v w z a : Nat) (x : Nat)
    (bound : 100000 ≤ v ∧ 100000 ≤ w ∧ 100000 ≤ z ∧ 100000 ≤ a) (h : x < 100000) :
    10*(2*x)+2*(2*x-2*l)+10*(2*x-2*u) =
      2*(10*x + (([l,u,v,w,z,a].zip [2,10,2,8,3,2]).map (fun (floor,rate) => (x-floor)*rate)).sum) := by
  simp [List.zip, show x-v=0 by omega, show x-w=0 by omega, show x-z=0 by omega, show x-a=0 by omega]
  omega
theorem double_income_24 (f : Filing) (x : Nat) (h : x < 100000) :
    steps24 f (2*x) = 2*Elections.historicalCents .base24 f x := by
  cases f <;> apply two_first <;> first | exact h | decide +kernel
def tax24At (state : Bool) (f : Filing) (rep : Int) : Int :=
  if state then California.schedule (bands24 f) rep else ((steps24 f rep.toNat+100)/200:Nat)
def table24 (state : Bool) (f : Filing) (taxable : Int) :=
  tax24At state f (priorPlace state taxable)
def ordinary24 (state : Bool) (f : Filing) (ti : Nat) :=
  if state || ti < 100000 then (table24 state f ti).toNat
  else (Elections.historicalCents .base24 f ti+50)/100
theorem prior_schedules (f : Filing) (ti : Nat) (greater : 100000 < ti) :
    ordinary24 true f ti = (California.schedule (bands24 f) ti).toNat ∧
    ordinary24 false f ti = (Elections.historicalCents .base24 f ti+50)/100 := by
  simp [ordinary24,table24,tax24At,priorPlace,California.taxInput,
        show ¬ti < 100000 by omega, show ¬(ti:Int) ≤ 100000 by omega]
end TaxLaw.Assess
