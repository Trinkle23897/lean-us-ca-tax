import TaxLaw.CouponAccrual
import TaxLaw.BusinessDays
namespace TaxLaw.Coupon
open Lean
open California (Date)
def Bucket.proportional (b : Bucket) (n d : Nat) : Bucket :=
  ⟨Markets.scaled b.exemptCents n d,Markets.scaled b.taxableCents n d,
   Markets.scaled b.otherCents n d⟩

-- The buyer holds every day from acquisition. Report [a,b) using
-- differences of cumulative amounts so that calendar years telescope.
def atDay (q : Note) (us : Bool) (t : Date) : Option Bucket :=
  if !t.valid then none else
  if t.stamp ≤ q.bought.stamp then some ⟨0,0,0⟩ else
  if t.stamp ≥ q.due.stamp then some (toDate q us q.periods) else do
    let i ← (List.range q.periods).find? (fun j =>
      (day q j).stamp ≤ t.stamp && t.stamp < (day q (j+1)).stamp)
    let initial := toDate q us i
    let finish := toDate q us (i+1)
    let first := civilDay (day q i)
    let length := civilDay (day q (i+1))-first
    let elapsed := civilDay t-first
    if length == 0 || elapsed ≥ length then none
    else some (initial.add ((finish.minus initial).proportional elapsed length))

structure Window where
  firstDay : Date
  untilExclusive : Date
  allocation : Bucket
  startingBasis : Nat
  closingBasis : Nat
  deriving Repr, ToJson, DecidableEq

def duration (q : Note) (u : Bool) (a b : Date) : Option Window :=
  match atDay q u a,atDay q u b with
  | some x,some y =>
    if a.stamp < b.stamp && x.below y then
      some ⟨a,b,y.minus x,q.purchasedCents+x.oid,q.purchasedCents+y.oid⟩ else none
  | _,_ => none

theorem interval (q : Note) (u : Bool) (a b : Date) (r : Window)
    (ok : duration q u a b = some r) :
    r.closingBasis = r.startingBasis + r.allocation.exemptCents + r.allocation.taxableCents ∧
    ∃ x y, atDay q u a = some x ∧ atDay q u b = some y ∧ x.below y ∧
      r.allocation = y.minus x ∧ r.startingBasis = q.purchasedCents+x.oid ∧
      r.closingBasis = q.purchasedCents+y.oid := by
  unfold duration at ok
  split at ok <;> try contradiction
  rename_i x y hx hy
  split at ok <;> try contradiction
  rename_i g
  obtain ⟨_,le⟩ := Bool.and_eq_true_iff.mp g
  cases ok
  refine ⟨?_,x,y,hx,hy,le,rfl,rfl,rfl⟩
  simp only [Bucket.below,Bool.and_eq_true,decide_eq_true_eq] at le
  simp only [Bucket.oid,Bucket.minus]
  omega

theorem next_year (q : Note) (u : Bool) (a b c : Date) (one two all : Window)
    (p : duration q u a b = some one) (z : duration q u b c = some two)
    (t : duration q u a c = some all) :
    one.closingBasis = two.startingBasis ∧
    one.allocation.add two.allocation = all.allocation := by
  obtain ⟨_,x,y,i,j,l,s,_,b₁⟩ := interval _ _ _ _ _ p
  obtain ⟨_,v,w,n,m,k,e,b₂,_⟩ := interval _ _ _ _ _ z
  obtain ⟨_,u',w',h,g,_,x',_⟩ := interval _ _ _ _ _ t
  cases Option.some.inj (j.symm.trans n)
  cases Option.some.inj (i.symm.trans h)
  cases Option.some.inj (m.symm.trans g)
  refine ⟨b₁.trans b₂.symm,?_⟩
  simp only [Bucket.below,Bool.and_eq_true,decide_eq_true_eq] at l k
  simp only [s,e,x',Bucket.add,Bucket.minus,Bucket.mk.injEq]
  omega
end TaxLaw.Coupon
