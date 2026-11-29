import TaxLaw.FoodDefinition
namespace TaxLaw.Dine
open Lean
-- Test representative sales at one location. Label zones differently
-- only if there is physical separation preventing free passage. No
-- register number is needed. All receipts are net of sales tax.
structure Site where
  seller : Nat
  location : Nat
  freePassageZone : Nat
  deriving ToJson, FromJson, DecidableEq, Repr

-- Disjoint buckets. Admission and vending are not clauses (1),(2),
-- (3) or (7). No cooked food sold as a meal is counted twice.
structure Totals where
  specifiedRetail : Nat
  remainingRetail : Nat
  foodForResale : Nat
  nonfood : Nat
  unsuitableColdToGo : Nat
  deriving ToJson, FromJson, DecidableEq, Repr

def plus (a b : Totals) : Totals :=
  ⟨a.specifiedRetail+b.specifiedRetail,a.remainingRetail+b.remainingRetail,
    a.foodForResale+b.foodForResale,a.nonfood+b.nonfood,a.unsuitableColdToGo+b.unsuitableColdToGo⟩

structure Operation where
  keys : Site
  amounts : Totals
  deriving ToJson, FromJson, Repr

def collect (s : Site) : List Operation → Totals
  | [] => ⟨0,0,0,0,0⟩
  | op::ops =>
    if op.keys = s then plus op.amounts (collect s ops) else collect s ops

theorem single_location (s : Site) (op : Operation) (ops : List Operation) :
    ((op.keys.seller ≠ s.seller ∨ op.keys.location ≠ s.location ∨
       op.keys.freePassageZone ≠ s.freePassageZone) →
      collect s (op::ops) = collect s ops) ∧
    (op.keys = s → collect s (op::ops) = plus op.amounts (collect s ops)) := by
  simp only [collect]; grind

theorem separate_registers (s : Site) (x y : Totals) (ops : List Operation) :
    collect s (⟨s,x⟩ :: ⟨s,y⟩ :: ops) = collect s (⟨s,plus x y⟩ :: ops) := by
  simp [collect,plus,Nat.add_assoc]

def Totals.retail (v : Totals) := v.specifiedRetail + v.remainingRetail
def Totals.food (v : Totals) := v.retail + v.foodForResale
def Totals.gross (v : Totals) := v.food + v.nonfood

def above (n d : Nat) : Bool := 5*n > 4*d

-- Both Reg. 1603(c) and the audit manual exclude unsuitable
-- cold food to go from the taxable-food test. Gross-receipts bases
-- must also be reconciled. Report a first test automatically only
-- if all three treatments of that excluded bucket agree.
def Totals.testA (v : Totals) : Option Bool :=
  let u := v.unsuitableColdToGo
  let low := above v.food (v.gross+u)
  let high := above (v.food+u) (v.gross+u)
  if low == high then some low else none

def Totals.testB (v : Totals) : Bool := above v.specifiedRetail v.retail

theorem cannot_round (x y : Nat) : above x y = true ↔ 100*x > 80*y := by
  simp [above]; omega

theorem stable_basis (v : Totals) (b : Bool) :
    v.testA = some b ↔ above v.food (v.gross+v.unsuitableColdToGo) = b ∧
      above v.food v.gross = b ∧ above (v.food+v.unsuitableColdToGo) (v.gross+v.unsuitableColdToGo) = b := by
  cases b <;> simp [Totals.testA,above] <;> grind

def ratioEvidence (v : Totals) : Lists.Evidence :=
  ⟨some true,.checks [(18,v.testA),(19,some v.testB)]⟩

def Totals.both (v : Totals) := Lists.combine true [v.testA,some v.testB]

theorem tests_together (v : Totals) (b : Bool) :
    Lists.read (.logic .allOf) [18,19] (ratioEvidence v) = .resolved (.test (.condition b)) ↔
      v.both = some b := by
  unfold ratioEvidence Totals.both
  cases v.testA with
  | none => cases b <;> cases v.testB <;> decide +kernel
  | some k => cases k <;> cases b <;> cases v.testB <;> decide +kernel

theorem covered_receipts (v : Totals) (q : v.unsuitableColdToGo = 0) :
    v.both = some true ↔
      5*v.food > 4*v.gross ∧ 5*v.specifiedRetail > 4*v.retail := by
  simp [Totals.both,Totals.testA,Totals.testB,q,above,Lists.combine]

-- CDTFA publication 22 / Audit Manual §0809.10, 90-day example.
-- For this example all activities are conducted by the same seller.
def shop : Site := ⟨1,1,1⟩
def cafe : Totals := ⟨(85000+4000)*100,5000*100,0,6000*100,0⟩
def adjoining (keys : Site) := [Operation.mk shop cafe,⟨keys,⟨0,6000000,0,0,0⟩⟩]

theorem manual_example :
    cafe.specifiedRetail = 8900000 ∧ cafe.retail = 9400000 ∧ cafe.gross = 10000000 ∧
    cafe.both = some true ∧ (collect shop (adjoining shop)).both = some false ∧
    (collect shop (adjoining ⟨1,1,2⟩)).both = some true := by decide +kernel
end TaxLaw.Dine
