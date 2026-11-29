import TaxLaw.OptionalDistrict
namespace TaxLaw.OptionalSales
open Lean
/-! Ordered chronological itinerary. Day numbers count from 1 January.
    Each endpoint belongs only to the incoming interval. -/
def clip (a b lo stop : Nat) : Nat := min b stop - max a lo

def quarters (a b : Nat) : List (Date × Nat) :=
  [(⟨2025,1,1⟩,clip a b 0 90),(⟨2025,4,1⟩,clip a b 90 181),
   (⟨2025,7,1⟩,clip a b 181 273),(⟨2025,10,1⟩,clip a b 273 365)]

def offset (d : Date) := civilDay d - civilDay ⟨2025,1,1⟩

theorem quarter_boundaries :
    ((quarters 0 365).map (offset ∘ Prod.fst)) = [0,90,181,273] ∧
    offset ⟨2026,1,1⟩ = 365 := by decide +kernel

theorem partition_quarters (a b : Nat) (hi : b ≤ 365) :
    ((quarters a b).map Prod.snd).sum = b - a := by
  simp only [quarters,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,clip]
  omega

theorem on_move_day (a b c lo hi : Nat) (left : a ≤ b) (right : b ≤ c) :
    clip a b lo hi + clip b c lo hi = clip a c lo hi := by
  unfold clip; omega

inductive Outside where
  | noLocal
  | verifiedLocalRate (ratePPM : Nat)
  | table (verified : Group) (ratePPM : Nat)
  deriving FromJson,ToJson,Repr

inductive Place where
  | california (address : California.Sales.Location)
  | nevada (combinedPPM : Nat)
  | outside (state : State) (method : Outside)
  deriving FromJson,ToJson,Repr

def Place.state : Place → State
  | .california _ => .CA
  | .nevada _ => .NV
  | .outside s _ => s

structure Move where
  first : Date
  place : Place
  deriving FromJson,ToJson,Repr

structure Stay where
  start : Nat
  past : Nat
  place : Place
  deriving ToJson,Repr

def stops (a : Nat) (site : Place) : List Move → Option (List Stay)
  | [] => if a < 365 then some [⟨a,365,site⟩] else none
  | m::xs =>
    let b := offset m.first
    if m.first.valid2025 && a < b then
      (stops b m.place xs).map (⟨a,b,site⟩ :: ·)
    else none

def days (s : Stay) := s.past - s.start

theorem whole_period (a : Nat) (site : Place) (xs : List Move) (ys : List Stay)
    (ok : stops a site xs = some ys) :
    a + (ys.map days).sum = 365 ∧ ∀ s ∈ ys, a ≤ s.start ∧ s.start < s.past ∧ s.past ≤ 365 := by
  induction xs generalizing a site ys with
  | nil =>
    simp only [stops] at ok
    split at ok <;> try contradiction
    cases ok
    simp [days]; omega
  | cons m xs ih =>
    simp only [stops] at ok
    split at ok <;> try contradiction
    cases e : stops (offset m.first) m.place xs with
    | none => simp [e] at ok
    | some rest =>
      have k := ih _ _ _ e
      simp only [e,Option.map_some,Option.some.injEq] at ok
      subst ys
      simp only [Bool.and_eq_true, decide_eq_true_eq] at *
      constructor
      · simp only [List.map_cons,List.sum_cons,days]; omega
      · intro s mem
        rcases List.mem_cons.mp mem with h | h
        · subst s; dsimp; omega
        · have p := k.2 s h; omega

def covers (s : Stay) (day : Nat) : Bool := decide (s.start ≤ day ∧ day < s.past)

theorem one_home (day : Nat) (a : Nat) (site : Place) (xs : List Move) (ys : List Stay)
    (ok : stops a site xs = some ys) :
    (ys.filter (fun s => covers s day)).length = if a ≤ day ∧ day < 365 then 1 else 0 := by
  induction xs generalizing a site ys with
  | nil => simp only [stops] at ok; split at ok <;> try contradiction
           cases ok; simp only [List.filter_cons,covers,List.filter_nil]; grind
  | cons m xs ih =>
    simp only [stops] at ok
    split at ok <;> try contradiction
    cases e : stops (offset m.first) m.place xs with
    | none => simp [e] at ok
    | some rest =>
      have p := (whole_period _ _ _ _ e).1
      have q := ih _ _ _ e
      simp only [e,Option.map_some,Option.some.injEq] at ok
      subst ys
      rw [List.filter_cons]
      simp only [covers] at *
      grind
end TaxLaw.OptionalSales
