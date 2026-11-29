import TaxLaw.LatePair
namespace TaxLaw.Additions
open SourceReading Procedure Merchants Lean
open Remedy Payments
structure Event where
  day : Date
  cents : Nat
  deriving Repr,DecidableEq,ToJson
def paidHere (earlier own total : Nat) := min own (total-earlier)
def share (earlier own alreadyPaid payment : Nat) :=
  paidHere earlier own (alreadyPaid+payment) - paidHere earlier own alreadyPaid
theorem fifo (a b t u : Nat) (h : t+u ≤ a) : share a b t u = 0 := by
  unfold share paidHere; omega
theorem indivisible (a b c n m : Nat) :
    share a b n m + share (a+b) c n m = share a (b+c) n m := by
  unfold share paidHere; omega
def datedShares (earlier own alreadyPaid : Nat) : List Event → List Event
  | [] => [⟨date25,own-paidHere earlier own alreadyPaid⟩]
  | x::xs => ⟨x.day,share earlier own alreadyPaid x.cents⟩ ::
    datedShares earlier own (alreadyPaid+x.cents) xs
theorem every_cent (prior needed : Nat) (p : List Event) (t : Nat) :
    ((datedShares prior needed t p).map Event.cents).sum + paidHere prior needed t = needed := by
  induction p generalizing t with
  | nil => simp [datedShares,paidHere]; omega
  | cons x xs ih =>
    have h := ih (t+x.cents)
    simp only [datedShares,List.map_cons,List.sum_cons,share,paidHere] at *
    omega
def nominal (q : Four) : List Event :=
  [⟨⟨2025,4,15⟩,q.first⟩,⟨⟨2025,6,15⟩,q.second⟩,⟨⟨2025,9,15⟩,q.third⟩,⟨⟨2026,1,15⟩,q.last⟩]
/-- Noncompounding rate-weighted cent-days, denominator 36500.
    June 15 was Sunday. June 16 counts as timely only for that installment. -/
def units (us : Bool) (due : Date) (event : Event) :=
  let payable := if due.stamp == 20250615 then 20250616 else due.stamp
  let first := civilDay due
  let last := min (civilDay event.day) (civilDay date25)
  let plus := if us then 0 else min last (civilDay ⟨2025,6,30⟩)-first
  if event.day.stamp ≤ payable then 0 else event.cents*(7*(last-first)+plus)
theorem sunday (us : Bool) (d : Date) (n : Event) (june : d.stamp = 20250615)
    (monday : n.day.stamp ≤ 20250616) : units us d n = 0 := by simp [units,june,monday]
def byQuarter (us : Bool) (paid : List Event) (prior : Nat) : List Event → List Nat
  | [] => []
  | a::as => ((datedShares prior a.cents 0 paid).map (units us a.day)).sum ::
    byQuarter us paid (prior+a.cents) as
def penaltyCents (u : Nat) := (u+18250)/36500
end TaxLaw.Additions
