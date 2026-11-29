import TaxLaw.OptionalRates
namespace TaxLaw.OptionalSales
open Lean
structure Part where
  startsQuarter : Date
  weight : Nat
  quote : Rate
  deriving DecidableEq,Repr,ToJson

def pieces (s : Place) (y k : Nat) : List (Date × Nat) → Option (List Part)
  | [] => some []
  | (d,n)::xs => do
    let tail ← pieces s y k xs
    if n == 0 then some tail else
    let q ← priced s d y k
    some (⟨d,n,q⟩ :: tail)

theorem each_rate (s : Place) (y k : Nat) (xs : List (Date × Nat)) (ys : List Part)
    (ok : pieces s y k xs = some ys) :
    (ys.map Part.weight).sum = (xs.map Prod.snd).sum ∧
    ∀ p ∈ ys, 0 < p.weight ∧ (p.startsQuarter,p.weight) ∈ xs ∧
      priced s p.startsQuarter y k = some p.quote := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    obtain ⟨d,n⟩ := x
    cases h : pieces s y k xs with
    | none => simp [pieces,h] at ok
    | some tail =>
      have w := ih _ h
      simp only [pieces,h,bind,Option.bind,beq_iff_eq] at ok
      by_cases z : n = 0
      · simp [z] at ok; subst ys; simp [z,w.1]; grind
      · cases e : priced s d y k with
        | none => simp [z,e] at ok
        | some q =>
          simp [z,e] at ok; subst ys; simp [w.1,e]; grind

def visits (y k : Nat) : List Stay → Option (List Part)
  | [] => some []
  | s::rest => do
    let xs ← pieces s.place y k (quarters s.start s.past)
    let tail ← visits y k rest
    some (xs ++ tail)

theorem each_visit (y k : Nat) (xs : List Stay) (ps : List Part)
    (ok : visits y k xs = some ps) (hi : ∀ s ∈ xs, s.past ≤ 365) :
    (ps.map Part.weight).sum = (xs.map days).sum ∧
    ∀ p ∈ ps, ∃ s ∈ xs, priced s.place p.startsQuarter y k = some p.quote ∧
      (p.startsQuarter,p.weight) ∈ quarters s.start s.past ∧ 0 < p.weight := by
  induction xs generalizing ps with
  | nil => cases ok; simp
  | cons s xs ih =>
    cases e : pieces s.place y k (quarters s.start s.past) with
    | none => simp [visits,e] at ok
    | some a =>
      cases f : visits y k xs with
      | none => simp [visits,e,f] at ok
      | some b =>
        simp [visits,e,f] at ok; subst ps
        obtain ⟨u,t⟩ := each_rate _ _ _ _ _ e
        obtain ⟨v,w⟩ := ih _ f (fun j m => hi j (by simp [m]))
        rw [partition_quarters _ _ (hi _ (by simp))] at u
        constructor
        · simp [u,v,days]
        · intro p m
          rcases List.mem_append.mp m with m | m
          · exact ⟨s,by simp,(t _ m).2.2,(t _ m).2.1,(t _ m).1⟩
          · obtain ⟨j,l,o⟩ := w _ m
            exact ⟨j,by simp [l],o⟩

def year (y k : Nat) (site : Place) (moves : List Move) :=
  (stops 0 site moves).bind (visits y k)

theorem year_once (y k : Nat) (s : Place) (xs : List Move) (ps : List Part)
    (ok : year y k s xs = some ps) :
    (ps.map Part.weight).sum = 365 ∧
    ∃ stays, stops 0 s xs = some stays ∧
      ∀ p ∈ ps, ∃ t ∈ stays, priced t.place p.startsQuarter y k = some p.quote ∧
        (p.startsQuarter,p.weight) ∈ quarters t.start t.past ∧ 0 < p.weight := by
  cases h : stops 0 s xs with
  | none => simp [year,h] at ok
  | some ys =>
    simp only [year,h,Option.bind_some] at ok
    have w := whole_period _ _ _ _ h
    have v := each_visit y k ys ps ok (fun t m => (w.2 t m).2.2)
    exact ⟨by omega,ys,rfl,v.2⟩
end TaxLaw.OptionalSales
