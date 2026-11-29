import TaxLaw.MeasuredEarnings
import TaxLaw.RegularReturn
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual
structure Schedule where
  filing : Filing
  taxable : Nat
  deriving Repr,ToJson,FromJson
def ordinaryUS (x : Schedule) := C.line16Tax x.filing x.taxable
def PrintedTax (x : Schedule) (dollars : Int) :=
   (x.taxable < 100000 ∧ Printed.entry x.filing x.taxable Printed.irs.lines = some dollars) ∨
   (100000 ≤ x.taxable ∧ dollars = (C.tcwCents x.filing x.taxable+50)/100)
theorem both_methods (x : Schedule) (dollars : Int) :
    some (ordinaryUS x) = some dollars ↔ PrintedTax x dollars := by
  by_cases k : x.taxable < 100000
  · have p := Printed.federal x.filing x.taxable (by omega) (by omega)
    simp [PrintedTax,ordinaryUS,k,p,show ¬100000 ≤ x.taxable by omega]
  · have p := C.tcw_eq_schedule x.filing x.taxable (by omega)
    simp only [PrintedTax,ordinaryUS,k,p,C.line16Tax,Option.some.injEq,
             show ¬(x.taxable:Int) < 100000 by omega, show 100000 ≤ x.taxable by omega,
             ↓reduceIte, false_and,false_or,true_and]
    unfold C.scheduleTax roundDollar
    omega

structure Preferred where
  normal : Schedule
  eligibleGain : Nat
  specialScheduleD : Bool
  deriving Repr,ToJson,FromJson
structure TaxedAt where
  ordinary : Int
  zero : Int
  fifteen : Int
  twenty : Int
  scheduleCents : Int
  referenceDollar : Int
  deriving Repr,DecidableEq,ToJson
-- Distinguish an exact-cents §1(h) calculation and Form 1040 line
-- 16 with separate rounding and the table on the ordinary part.
def computeGain (f : Filing) (t g : Nat) : TaxedAt :=
  let x := C.split f t g
  ⟨x.ordinary,x.zero,x.fifteen,x.twenty,C.regularCents f t g,C.regularTax f t g⟩
def preferred (x : Preferred) :=
  if x.specialScheduleD then none else some (computeGain x.normal.filing x.normal.taxable x.eligibleGain)
def Allocated (f : Filing) (t g : Nat) (p : TaxedAt) :=
    let w := C.qdcg f t g
    p.ordinary = w.l5 ∧ p.zero = w.l9 ∧ p.fifteen = w.l17 ∧ p.twenty = w.l20 ∧
    p.ordinary+p.zero+p.fifteen+p.twenty = t ∧ p.scheduleCents = C.regularCents f t g ∧
    p.referenceDollar = (if 0 < g then min w.l23 w.l24 else C.line16Tax f t) ∧
    p.referenceDollar ≤ ordinaryUS ⟨f,t⟩
theorem breakdown (f : Filing) (t g : Nat) (r : TaxedAt) :
    computeGain f t g = r ↔ Allocated f t g r := by
  have e := C.worksheet_lines_eq f t g (by omega) (by omega)
  have a := (C.split_facts f t g (by omega) (by omega)).2.2.2.2.1
  have k := C.regularTax_le f t g
  have m : (C.qdcg f t g).l25 = min (C.qdcg f t g).l23 (C.qdcg f t g).l24 := by dsimp only [C.qdcg]
  cases r
  simp only [computeGain,TaxedAt.mk.injEq,Allocated,ordinaryUS,C.regularTax,m] at *
  grind
theorem regular_and_preferred (x : Preferred) (p : TaxedAt) :
   preferred x = some p ↔ ¬x.specialScheduleD ∧
     Allocated x.normal.filing x.normal.taxable x.eligibleGain p := by
  simp [preferred,breakdown]
end TaxLaw.ParentLaw
