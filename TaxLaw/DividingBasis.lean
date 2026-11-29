import TaxLaw.MarketableDistribution
namespace TaxLaw.PropertyPartnerLaw
open Lean
/-- §732(c). Each class has an exact common denominator. The
    input order is retained within the class, including zero rows. -/
structure Asset where
 cost : Nat
 fair : Nat
 deriving Repr,FromJson,ToJson
def up (x : Asset) := x.fair-x.cost
def down (x : Asset) := x.cost-x.fair
def preserved (x : Asset) := min x.cost x.fair
def total (xs : List Asset) (f : Asset → Nat) := (xs.map f).sum

theorem add_totals (xs : List Asset) (f g : Asset → Nat) :
    total xs (fun x=>f x+g x) = total xs f+total xs g := by
  unfold total; induction xs <;> simp_all <;> omega
theorem each_times (xs : List Asset) (f : Asset → Nat) (n : Nat) :
    total xs (fun x=>f x*n) = total xs f*n := by
  unfold total; induction xs <;> simp_all [Nat.add_mul]
theorem basis_parts (xs : List Asset) :
    total xs Asset.cost = total xs preserved + total xs down := by
  rw [←add_totals]
  congr 1; funext x; simp only [preserved,down]; omega

structure Assignment where
 denominator : Nat
 numerators : List Nat
 deriving Repr,DecidableEq,ToJson

def fill (xs : List Asset) (d : Nat) (amount : Asset → Nat) :=
 Assignment.mk d (xs.map amount)
def allocated (xs : List Asset) (due : Nat) : Option Assignment :=
 let c := total xs Asset.cost
 let more := total xs up
 let less := total xs down
 let m := total xs Asset.fair
 if c=due then some (fill xs 1 Asset.cost)
 else if c<due then
   if due-c ≤ more then
       some (fill xs more (fun x=>x.cost*more+up x*(due-c)))
   else if m=0 then none
   else some (fill xs m (fun x=>(x.cost+up x)*m+x.fair*(due-c-more)))
 else if c-due ≤ less then
       some (fill xs less (fun x=>preserved x*less+down x*(less-(c-due))))
 else some (fill xs (c-less) (fun x=>preserved x*due))

def Assigned (y : Assignment) (xs : List Asset) (n : Nat) :=
 0 < y.denominator ∧ y.numerators.length = xs.length ∧ y.numerators.sum = n*y.denominator

theorem correct_fill (xs : List Asset) (d n : Nat) (f : Asset → Nat)
    (positive : 0<d) (s : total xs f = n*d) : Assigned (fill xs d f) xs n :=
 ⟨positive,List.length_map ..,s⟩

theorem exact_fraction (xs : List Asset) (n : Nat) (v : Assignment)
   (ok : allocated xs n = some v) : Assigned v xs n := by
 have parts := basis_parts xs
 unfold allocated at ok
 dsimp only at ok
 split at ok
 · cases ok; apply correct_fill <;> omega
 split at ok
 · split at ok
   · cases ok; apply correct_fill
     · omega
     rw [add_totals,each_times,each_times]
     rw [Nat.mul_comm (total xs up) (n-total xs Asset.cost),←Nat.add_mul]
     congr 1; omega
   split at ok
   · cases ok
   cases ok;apply correct_fill
   · omega
   rw [add_totals,each_times,each_times,add_totals,
       Nat.mul_comm (total xs Asset.fair) (n-total xs Asset.cost-total xs up),←Nat.add_mul]
   congr 1;omega
 split at ok
 · cases ok;apply correct_fill
   · omega
   rw [add_totals,each_times,each_times,
       Nat.mul_comm (total xs down) (total xs down-(total xs Asset.cost-n)),←Nat.add_mul]
   congr 1;omega
 cases ok; apply correct_fill
 · omega
 rw [each_times,Nat.mul_comm]
 congr 1;omega
end TaxLaw.PropertyPartnerLaw
