import TaxLaw.PteInstallments
import TaxLaw.EntityElection
namespace TaxLaw.PteLedger
open Lean
open Quoted
open PassThrough
/-! An existing §17052.10 or §17052.11 award, consolidated by
    provision and first owner year. No SMLLC limit, disallowance or
    §17039(d) override. Year labels here denote consecutive complete
    personal tax years. Use the earlier expiring vintage first within
    the same statutory turn. -/
structure Lot where
  newerProvision : Bool
  firstOwnerYear : Nat
  available : Nat
  deriving DecidableEq, Repr, ToJson, FromJson

def turn (c : Lot) := if c.newerProvision then 8 else 7
def untilYear (c : Lot) := c.firstOwnerYear+5
def canUse (y : Nat) (c : Lot) := carryValid c.firstOwnerYear y
def precedes (l r : Lot) :=
  turn l < turn r || (turn l == turn r && l.firstOwnerYear < r.firstOwnerYear)

structure Movement where
  start : Lot
  lastEligibleYear : Nat
  used : Nat
  lapsed : Nat
  toNext : Nat
  deriving DecidableEq,Repr,ToJson

def available (y : Nat) (c : Lot) := if canUse y c then c.available else 0
def draw (y room : Nat) (c : Lot) : Movement :=
  let take := min room (available y c)
  let rest := c.available - take
  ⟨c,untilYear c,take,if y ≥ untilYear c then rest else 0,if y < untilYear c then rest else 0⟩

theorem last_chance (y a : Nat) (c : Lot) :
    let d := draw y a c
    (d.used > 0 ↔ a > 0 ∧ c.available > 0 ∧ c.firstOwnerYear ≤ y ∧ y ≤ untilYear c) ∧
    (y = untilYear c → d.used = min a c.available ∧ d.toNext = 0) ∧
    (untilYear c < y → d.lapsed = c.available ∧ d.toNext = 0) := by
  simp only [draw,available,canUse,untilYear,carryValid,Bool.and_eq_true,decide_eq_true_eq]
  grind

theorem survival (c : Lot) (h : c.firstOwnerYear=2025) (room : Nat) :
    (draw 2030 room c).used = min room c.available ∧ (draw 2031 room c).used = 0 := by
  simp [draw,available,canUse,carryValid,h]

theorem conserved (y room : Nat) (c : Lot) :
    let m := draw y room c
    m.used+m.lapsed+m.toNext = c.available ∧ m.used ≤ room := by
  simp only [draw,available]
  grind

def draws (y room : Nat) : List Lot → List Movement
  | [] => []
  | c::cs =>
    let d := draw y room c
    d :: draws y (room-d.used) cs

def total {α : Type} (f : α → Nat) (xs : List α) := (xs.map f).sum

theorem exhausted_first (y room : Nat) (c : Lot) (cs : List Lot)
    (h : room ≤ available y c) :
    draws y room (c::cs) = draw y room c :: draws y 0 cs := by
  rw [draws,show (draw y room c).used=room by simp [draw,h],Nat.sub_self]

theorem credit_ledger (y room : Nat) (cs : List Lot) :
    let ds := draws y room cs
    ds.map Movement.start = cs ∧
    total Movement.used ds = min room (total (available y) cs) ∧
    total Movement.used ds + total Movement.lapsed ds + total Movement.toNext ds = total Lot.available cs := by
  induction cs generalizing room with
  | nil => simp [draws,total]
  | cons c xs ih =>
    have z := conserved y room c
    have q := ih (room - (draw y room c).used)
    have first : (draw y room c).used = min room (available y c) := rfl
    have fixed : (draw y room c).start = c := rfl
    simp only [draws,List.map_cons,total,List.sum_cons,fixed] at *
    grind
end TaxLaw.PteLedger
