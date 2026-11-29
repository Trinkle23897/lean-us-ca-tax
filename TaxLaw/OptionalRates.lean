import TaxLaw.OptionalDays
namespace TaxLaw.OptionalSales
open Lean
/-- Line 1 annual table, line 2 annual base if there is a local
    table, and the numerator and denominator of the line 6 rate. -/
structure Rate where
  state : State
  annual : Nat
  localTable : Option Local
  localBasis : Nat
  extraPPM : Nat
  divisorPPM : Nat
  deriving Repr,DecidableEq,ToJson

def stateAmount (s : State) (income k : Nat) : Nat :=
  ((regional s).map fun p => amount p.data income k).getD 0

def inclusive (s : State) (income k full : Nat) : Option Rate := do
  let p ← regional s
  if p.method != .inclusive || full < p.ratePPM || full > 1000000 then none else
  let n := amount p.data income k
  some ⟨s,n,none,n,full-p.ratePPM,p.ratePPM⟩

def choose (s : State) (wherePaid : Outside) (income k : Nat) : Option Rate :=
  if s == .CA || s == .NV then none else
  let n := stateAmount s income k
  match wherePaid with
  | .noLocal => some ⟨s,n,none,0,0,10000⟩
  | .verifiedLocalRate r => do
    let p ← regional s
    if p.method != .ratio || r == 0 || p.ratePPM+r > 1000000 then none else
    some ⟨s,n,none,n,r,p.ratePPM⟩
  | .table g r => do
    let l ← group s g
    if r == 0 || r > 1000000 then none else
    some ⟨s,n,some l,amount (localPage l) income k,r,10000⟩

def priced (p : Place) (date : Date) (income k : Nat) : Option Rate :=
  match p with
  | .california loc => (California.Sales.locationRate date loc).bind (inclusive .CA income k)
  | .nevada ppm => inclusive .NV income k ppm
  | .outside s w => choose s w income k

theorem ca_included (y k ppm : Nat) : inclusive .CA y k ppm =
    if 72500 ≤ ppm ∧ ppm ≤ 1000000 then
      some ⟨.CA,stateAmount .CA y k,none,stateAmount .CA y k,ppm-72500,72500⟩
    else none := by
  simp only [inclusive,regional,bind,Option.bind,stateAmount,Option.map_some,Option.getD_some]
  grind

theorem nv_included (y k ppm : Nat) : inclusive .NV y k ppm =
    if 68500 ≤ ppm ∧ ppm ≤ 1000000 then
      some ⟨.NV,stateAmount .NV y k,none,stateAmount .NV y k,ppm-68500,68500⟩
    else none := by
  simp only [inclusive,regional,bind,Option.bind,stateAmount,Option.map_some,Option.getD_some]
  grind

theorem rate_parts (y k : Nat) (loc : California.Sales.Location) (d : Date) (q : Rate)
    (ok : priced (.california loc) d y k = some q) :
    California.Sales.locationRate d loc = some (72500 + q.extraPPM) ∧
    q.divisorPPM = 72500 ∧ q.localTable = none ∧
    q.localBasis = stateAmount .CA y k ∧ q.annual = q.localBasis := by
  cases r : California.Sales.locationRate d loc with
  | none => simp [priced,r] at ok
  | some v =>
    simp only [priced,r,Option.bind_some,ca_included] at ok
    split at ok <;> try contradiction
    cases ok; simp; omega

theorem alaska (y k r : Nat) (lo : 0 < r) (hi : r ≤ 1000000) :
    choose .AK (.table .allTaxingLocalities r) y k =
    some ⟨.AK,0,some .C,amount (localPage .C) y k,r,10000⟩ := by
  simp [choose,group,statewideLocal,stateAmount,regional,hi,Nat.ne_of_gt lo]
end TaxLaw.OptionalSales
