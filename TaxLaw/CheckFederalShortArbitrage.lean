import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalShortPeriods
import TaxLaw.CheckFederalEnergyCosts

namespace TaxLaw.CheckFederalShortArbitrage
open Lean StatutoryCheck

open California (Date)
open CheckFederalShortPositions
open CheckFederalShortPeriods
open CheckFederalEnergyCosts (Period)

-- Supply the open shorts of the same kind as one position, excluding
-- those discharged by the disposition. Test the actual end-of-day
-- inventory, including enforceable conversion and purchase rights.
structure Change where
  year : Period
  shorts : Scope
  disposal : Date
  netPositionCloses : Option Date
  deriving Repr, ToJson, FromJson

def endOfDay (c : Change) :=
  c.shorts.holdings.filter (fun p => !p.spouse && arbAt p c.disposal)

def removed (c : Change) :=
  c.shorts.holdings.filter (fun p =>
    !p.spouse && identified p.instrument p.arbitrage && p.disposed == some c.disposal)

def netCreated (c : Change) := min (qty (removed c)) (c.shorts.units-qty (endOfDay c))

def increment (c : Change) :=
  let endAmount := qty (endOfDay c)
  let before := endAmount+qty (removed c)
  (c.shorts.units-endAmount)-(c.shorts.units-before)

theorem new_net_only (c : Change) : netCreated c = increment c := by
  simp only [netCreated,increment]
  omega

def reenter (c : Change) (units : Nat) :=
  {c.shorts with
    units, opened := c.disposal, arbitrage := none,
    holdings := c.shorts.holdings.filter (fun p => !identified p.instrument p.arbitrage)}

-- For a still-open short only starts caused by an actual intervening
-- disposal are final. The other assignments still await closing.
def during (s : Scope) (year : Period) (pending : Bool) (xs : List Reset) :=
  xs.filter (fun r => year.includes r.start && (!pending || s.holdings.any (fun x =>
    x.id == r.lot && x.disposed.any (fun day => day == r.start))))

def verified (x : Change) :=
  x.year.valid && x.shorts.valid && x.disposal.valid && x.shorts.opened.stamp ≤ x.disposal.stamp &&
    x.netPositionCloses.all (fun d => d.valid && x.disposal.stamp ≤ d.stamp)

structure Additional where
  deemedShortDate : Date
  newlyShortUnits : Nat
  periodChangesThisYear : List Reset
  deriving Repr, DecidableEq, ToJson

def finalResets (x : Change) (n : Nat) (i : Inventory) : Additional :=
  ⟨x.disposal,n,during x.shorts x.year x.netPositionCloses.isNone i.resets⟩

def missing := "Check the arbitrage identification, dated rights, and net short after dispositions"
def compareFacts := "Supply substantial identity for the relevant investment holdings"

def considered (x : Change) :=
  x.shorts.arbs && !x.shorts.position1092b && x.disposal.stamp ≤ x.year.last.stamp &&
    x.netPositionCloses.all (fun d => x.year.first.stamp ≤ d.stamp)

def run (x : Change) : Outcome Additional :=
  if !verified x then .needs missing
  else if !considered x || netCreated x == 0 then .outside
  else match inventory (reenter x (netCreated x)) (x.netPositionCloses.getD x.year.last) true false with
    | none => .needs compareFacts
    | some i => .special (finalResets x (netCreated x) i)

def law (x : Change) (y : Outcome Additional) : Prop :=
  let added := increment x
  let periods := periodsDue (reenter x added) (x.netPositionCloses.getD x.year.last) true false
  (verified x = false ∧ y = .needs missing) ∨
  (verified x = true ∧
    ((¬(added > 0 ∧ considered x) ∧ y = .outside) ∨
     ((added > 0 ∧ considered x) ∧
      ((periods = none ∧ y = .needs compareFacts) ∨ ∃ i, periods = some i ∧ y = .special (finalResets x added i)))))

theorem arbitrage_disposal (x : Change) (y : Outcome Additional) : run x = y ↔ law x y := by
  simp only [run,law,new_net_only,period_rules]
  cases periodsDue (reenter x (increment x)) (x.netPositionCloses.getD x.year.last) true false <;>
    simp <;> grind

end TaxLaw.CheckFederalShortArbitrage
