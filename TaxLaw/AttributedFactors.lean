import TaxLaw.ReadingGroup
import TaxLaw.CorporateReturn
namespace TaxLaw.EnterpriseLaw
open Lean
open California.Enterprise (Factor)
-- The statute compares receipts, not form-line rounding. Inputs
-- are cents. Allocations retain their exact fractional amounts.
inductive Owner where
  | direct | salesAgent | independentSalesContractor
  | partnership | sCorp
  deriving DecidableEq,Repr,ToJson,FromJson
inductive FactorKind where
  | sales | property | wages
  deriving DecidableEq,Repr,ToJson,FromJson
structure Row where
  uniqueLot : Nat
  channel : Owner
  numerator : Nat
  denominator : Nat
  salesCents : Factor
  realAndTangiblePropertyCents : Factor
  compensationCents : Factor
  deriving Repr,ToJson,FromJson
def Row.select (r : Row) : FactorKind → Factor
  | .sales => r.salesCents
  | .property => r.realAndTangiblePropertyCents
  | .wages => r.compensationCents
def Row.fraction (r : Row) : Rat := (r.numerator:Rat)/r.denominator
def Row.supported (r : Row) :=
   0 < r.numerator && r.numerator ≤ r.denominator &&
   (r.numerator == r.denominator || r.channel == .partnership || r.channel == .sCorp) &&
   ([.sales,.property,.wages].all fun k => (r.select k).here ≤ (r.select k).total) &&
   (!(r.channel == .salesAgent || r.channel == .independentSalesContractor) ||
      r.realAndTangiblePropertyCents.total + r.compensationCents.total == 0)
theorem attributed_once (r : Row) (ok : r.supported) :
    r.denominator ≠ 0 ∧
    (r.numerator ≠ r.denominator → r.channel = .partnership ∨ r.channel = .sCorp) ∧
    (r.channel = .salesAgent ∨ r.channel = .independentSalesContractor →
       r.realAndTangiblePropertyCents.here + r.compensationCents.here = 0) := by
   simp [Row.supported,Row.select] at ok;grind
def line (r : Row) (k : FactorKind) (inside : Bool) : Rat :=
   let p := r.select k
   ((if inside then p.here else p.total:Nat):Rat) * r.fraction / 100
def gross (all : List Row) (k : FactorKind) (inside : Bool) :=
   (all.map fun x => line x k inside).sum
theorem attributed_amount (q : Row) (qs : List Row) (key : FactorKind) (inCA : Bool) :
   gross (q::qs) key inCA = line q key inCA + gross qs key inCA := by
   simp [gross]

def threshold : FactorKind → Nat
 | .sales => 757070
 | .property | .wages => 75707
theorem follows_index :
    CorpContact.limits 2025 735019 73502 73502 300 =
        some (threshold .sales,threshold .property,threshold .wages) := CorpContact.current_limits
def localPass (all : List Row) (k : FactorKind) : Bool :=
   let p := gross all k true
   decide (threshold k < p ∨ gross all k false < 4*p)
def Reached (all : List Row) (k : FactorKind) :=
   min (threshold k : Rat) (gross all k false / 4) < gross all k true
theorem strict_lesser (rs : List Row) (k : FactorKind) :
    localPass rs k ↔ Reached rs k := by
   unfold Reached localPass
   simp only [decide_eq_true_eq];grind
end TaxLaw.EnterpriseLaw
