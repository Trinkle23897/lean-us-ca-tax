import TaxLaw.OptionalPurchases
namespace TaxLaw.OptionalSales
open Lean
-- Keep fractional rates and dollars exact until the final line.
def line1 (ps : List Part) : Nat := (ps.map fun p => p.quote.annual * p.weight).sum

def line6 (ps : List Part) : Rat :=
  (ps.map fun p =>
    ((p.weight*p.quote.localBasis*p.quote.extraPPM : Nat) : Rat) /
    (365*p.quote.divisorPPM : Nat)).sum

def line7 (xs : List Charge) := (xs.map supplement).sum

def rounded (n d : Nat) := (2*n+d)/(2*d)
def stateAndLocal (ps : List Part) : Rat := (line1 ps : Rat)/365+line6 ps

def totalSales (ps : List Part) (cents : Nat) : Rat :=
  let t := stateAndLocal ps
  Rat.normalize ((cents:Int)*t.den+100*t.num) (100*t.den) (by have := t.den_pos; omega)

def finalDollars (x : Rat) := rounded x.num.toNat x.den

def ratioMoves (ps : List Part) :=
  ps.any fun p =>
    p.quote.localTable.isNone &&
    ps.any (fun q => q.quote.state != p.quote.state) &&
    ps.any (fun q => q.quote.state == p.quote.state && q.quote.extraPPM != p.quote.extraPPM)

theorem constant_state_table (ps : List Part) (amountPaid : Nat)
    (h : ∀ p ∈ ps, p.quote.annual = amountPaid) :
    line1 ps = amountPaid * (ps.map Part.weight).sum := by
  induction ps with
  | nil => simp [line1]
  | cons q qs ih =>
    rw [show line1 (q::qs) = q.quote.annual * q.weight + line1 qs from rfl,
        ih (fun p k => h p (by simp [k])),h _ (by simp)]
    simp [Nat.mul_add]

theorem ca_year (y k : Nat) (s : Place) (xs : List Move) (ps : List Part)
    (ok : year y k s xs = some ps)
    (ca : ∀ stays, stops 0 s xs = some stays → ∀ t ∈ stays, ∃ l, t.place = .california l) :
    line1 ps = stateAmount .CA y k * 365 ∧
    ∀ p ∈ ps, p.quote.divisorPPM = 72500 ∧ p.quote.localBasis = stateAmount .CA y k := by
  obtain ⟨total,stays,eq,quotes⟩ := year_once _ _ _ _ _ ok
  have all : ∀ p ∈ ps, p.quote.annual = stateAmount .CA y k ∧
        p.quote.divisorPPM = 72500 ∧ p.quote.localBasis = stateAmount .CA y k := by
    intro p h
    obtain ⟨t,m,x,_⟩ := quotes _ h
    obtain ⟨l,z⟩ := ca _ eq _ m
    rw [z] at x
    have b := rate_parts _ _ _ _ _ x
    grind
  exact ⟨by rw [constant_state_table _ _ (fun p k => (all p k).1),total],
         fun p k => (all p k).2⟩

theorem no_local_twice (ps : List Part) (h : ∀ p ∈ ps, p.quote.extraPPM = 0) :
    line6 ps = 0 := by
  unfold line6
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,ih (fun p k => h p (by simp [k])),h q (by simp),Nat.mul_zero]
    simp; grind

theorem specified_once (xs : List Charge) (x : Charge) :
    line7 (x::xs) = supplement x + line7 xs ∧
    (specified x.item = false → line7 (x::xs) = line7 xs) := by
  simp [line7,supplement]; grind
end TaxLaw.OptionalSales
