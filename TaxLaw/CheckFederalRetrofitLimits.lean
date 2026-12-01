import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalHomeEquipment

namespace TaxLaw.CheckFederalRetrofitLimits
open Lean StatutoryCheck

open CheckFederalEnergyCosts CheckFederalEnergyProofs CheckFederalHomeEquipment

-- Each entry keeps both the user's and the joint occupants' totals.
-- Joint occupants are distinct filing units (not the spouses on an MFJ).
structure Allocation where
  expense : Rat
  allCosts : Rat
  personal : Rat
  allCredits : Rat
  deriving DecidableEq

def initial (q : Charge) : Allocation :=
  let paid := q.personal + q.otherResidents
  ⟨q.personal,paid,q.personal*3/10,paid*3/10⟩

def plus (a b : Allocation) : Allocation :=
  ⟨a.expense+b.expense,a.allCosts+b.allCosts,a.personal+b.personal,a.allCredits+b.allCredits⟩

def addAll (xs : List Allocation) := xs.foldr plus ⟨0,0,0,0⟩

theorem sum_of_line (xs : List Allocation) :
    (addAll xs).personal = (xs.map (·.personal)).sum ∧
    (addAll xs).allCredits = (xs.map (·.allCredits)).sum ∧
    (addAll xs).allCosts = (xs.map (·.allCosts)).sum ∧
    (addAll xs).expense = (xs.map (·.expense)).sum := by
  induction xs with
  | nil => simp [addAll]
  | cons q qs ih =>
    simp [addAll,plus] at ih ⊢
    grind

def limit (ceiling : Rat) (a : Allocation) :=
  if a.allCredits ≤ ceiling then a
  else { a with
    personal := min a.personal (ceiling * a.expense / a.allCosts)
    allCredits := ceiling }

def eachOccupant (ceiling : Rat) (a : Allocation) :=
  let ratio := a.expense/a.allCosts
  { a with
    personal := if a.allCredits > ceiling then min (ratio*ceiling) a.personal else a.personal
    allCredits := min ceiling a.allCredits }

theorem apportioned (top : Rat) (a : Allocation) : limit top a = eachOccupant top a := by
  have same : a.expense / a.allCosts * top = top * a.expense / a.allCosts := by grind
  unfold limit eachOccupant
  simp only [same]
  cases a
  split <;> simp only [Allocation.mk.injEq] <;> grind

def separate (q : Charge) :=
  let a := initial q
  match q.kind with
  | .door => limit 25000 a
  | .centralAir | .water | .furnace | .panel => limit 60000 a
  | _ => a

def prescribed (q : Charge) :=
  let a := initial q
  if q.kind = .door then eachOccupant 25000 a
  else if q.kind ∈ [Line.centralAir,.water,.furnace,.panel] then eachOccupant 60000 a
  else a

theorem per_item_exact (q : Charge) : separate q = prescribed q := by
  cases k : q.kind <;> simp [separate,prescribed,k,apportioned]

def category (printed : Bool) (items : List Charge) (k : Line) :=
  let entries := items.filter (·.kind == k)
  let subtotal := addAll (entries.map separate)
  match k with
  | .barrier => limit 120000 subtotal
  | .door => limit 50000 subtotal
  | .window => limit 60000 subtotal
  | .audit => limit 15000 subtotal
  | .pumpAndBiomass => limit 200000 subtotal
  | _ => if printed then limit 60000 subtotal else subtotal

def annualCap (printed : Bool) (k : Line) : Option Rat :=
  if k = .barrier then some 120000
  else if k = .pumpAndBiomass then some 200000
  else if k = .door then some 50000
  else if k = .audit then some 15000
  else if k = .window ∨ printed then some 60000 else none

def regulated (p : Bool) (xs : List Charge) (k : Line) :=
  let items := xs.filter (·.kind == k)
  let a := addAll (items.map prescribed)
  ((annualCap p k).map (fun m => eachOccupant m a)).getD a

theorem categories_exact (b : Bool) (items : List Charge) (k : Line) :
    category b items k = regulated b items k := by
  have eq := funext per_item_exact
  simp only [category, regulated,eq]
  cases k <;> cases b <;> simp [annualCap,apportioned]

def regular : List Line :=
  [.barrier,.door,.window,.centralAir,.water,.furnace,.panel,.audit]

theorem categories_disjoint (k : Line) : k ∈ regular ↔ k ≠ .pumpAndBiomass := by
  cases k <;> decide +kernel

def total (printed : Bool) (items : List Charge) :=
  let base := addAll (regular.map (category printed items))
  let exceptional := category printed items .pumpAndBiomass
  min 120000 (limit 120000 base).personal + min 200000 exceptional.personal

def capped (p : Bool) (xs : List Charge) :=
  let exempt := regulated p xs .pumpAndBiomass
  let other := addAll (regular.map (regulated p xs))
  min 200000 exempt.personal + min 120000 (eachOccupant 120000 other).personal

theorem annual_limits (printed : Bool) (entries : List Charge) :
    total printed entries = capped printed entries := by
  have table := funext (categories_exact printed entries)
  simp only [total,capped,table,apportioned,Rat.add_comm]

theorem individual_limit (b : Bool) (items : List Charge) : total b items ≤ 320000 := by
  unfold total
  grind

theorem sharing_the_same_panel :
    cash (total false [⟨.panel,400000,100000⟩]) = ⟨48000,1⟩ ∧
    cash (total false [⟨.panel,100000,400000⟩]) = ⟨12000,1⟩ := by decide +kernel

theorem distinct_items_same_type :
    cash (total false [⟨.centralAir,200000,0⟩,⟨.centralAir,200000,0⟩]) = ⟨120000,1⟩ ∧
    cash (total true [⟨.centralAir,200000,0⟩,⟨.centralAir,200000,0⟩]) = ⟨60000,1⟩ := by decide +kernel

end TaxLaw.CheckFederalRetrofitLimits
